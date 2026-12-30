"""Strict Lean 4.37.1 standalone module gate. Run at checkout root."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
ROOT = Path.cwd()
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = {'GroupedTransfer.lean': {'Init'}, 'ci/Statements.lean': {'Init', 'GroupedTransfer'}}
MANIFEST = Path('SHA256SUMS.txt')


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def integrity():
    def walk_error(error):
        raise error

    files = set()
    for directory, dirs, names in os.walk('.', onerror=walk_error):
        if directory == '.' and '.git' in dirs:
            dirs.remove('.git')
        if directory == '.' and '.git' in names:
            names.remove('.git')  # Git worktree metadata
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        for name in names:
            path = Path(directory, name)
            require(path.is_file(), f'not a regular file {path}')
            files.add(str(path))
    listed = set()
    manifest = MANIFEST.read_bytes()
    for line in manifest.decode('utf-8').splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    required = {WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain', 'verify_theorem.py',
                'LICENSE', 'README.md', 'PROOF_BD_LE_4.md', 'P1_FIX_RESULT.md'}
    require(required <= listed, f'missing files {sorted(required - listed)}')
    # The BSD sha256sum on macOS does not implement GNU --strict.
    checker = ['shasum', '-a', '256'] if sys.platform == 'darwin' else ['sha256sum']
    subprocess.run([*checker, '--strict', '--check', MANIFEST], check=True)
    return listed, manifest


# Inspect compiled declarations directly. No name extraction from source
# and no matching pretty-printed messages on stdout.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  let data := env.header.moduleData[idx.toNat]!
  for name in data.constNames do
    let info ← getConstInfo name
    if info.isUnsafe || info.isPartial then throwError "untrusted declaration {name}"
    match info with
    | .axiomInfo _ => throwError "custom axiom {name}"
    | .thmInfo _ =>
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {name}"
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
    | _ => pure ()
  let imports := data.imports.map fun imp => imp.module.toString
  IO.FS.writeFile "observed.json" (toJson (imports, rows)).compress
"""


def compile_proofs(proofs, temp):
    require(list(proofs) == list(MODULES) and all(proofs.values()), 'expected both proof modules')
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    version = subprocess.check_output(['lean', '--version'], cwd=build, env=env,
                                      text=True, timeout=120)
    require(version.startswith('Lean (version 4.37.1,'), f'wrong Lean version {version!r}')
    print(version, end='', flush=True)
    lean = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
    for path, expected in proofs.items():
        require(isinstance(expected, dict), f'expected theorem map in {path}')
        # Conservative source screen, in addition to inspecting compiled declarations.
        banned = re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|'
                           r'set_option|extern|implemented_by|run_cmd|elab)\b',
                           Path(path).read_text(encoding='utf-8'))
        if banned:
            raise SystemExit(f'{path} forbidden token {banned[0]}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        module = path[:-5].replace('/', '.')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        subprocess.run([*lean, '-o', path[:-5] + '.olean', path],
                       cwd=build, env=env, check=True, timeout=1200)
        probe = temp / 'BackfillAudit.lean'
        probe.write_text(PROBE.replace('MODULE', module))
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
        imports, rows = json.loads(result.read_text())
        require(set(imports) == MODULES[path], f'{path} unexpected imports {imports}')
        observed = unique(rows)
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)


def smoke(tests, sources, temp):
    require(isinstance(tests, list) and len(tests) == len(sources),
            'expected one full invocation per companion')
    remaining = set(sources)
    for index, test in enumerate(tests):
        require(test.keys() == {'source', 'args', 'stdout_lines', 'stdout_sha256',
                                'counts', 'stderr'}, f'bad smoke entry {index}')
        src = test['source']
        require(src in remaining and test['args'] == [] and test['stderr'] == '',
                f'bad invocation {index}')
        remaining.remove(src)
        if src.endswith('.cpp'):
            binary = temp / f'companion{index}'
            subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                            '-Werror', str(ROOT / src), '-o', str(binary)],
                           check=True, timeout=240)
            program = [str(binary)]
        else:
            program = [sys.executable, '-I', '-B', src]

        extra = subprocess.run([*program, '--unexpected'], stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=15)
        require(extra.returncode > 0 and not extra.stdout and extra.stderr.startswith(b'usage:'),
                f'{src} did not reject extra arguments cleanly')
        run = subprocess.run(program, stdin=subprocess.DEVNULL, capture_output=True, timeout=300)
        require(run.returncode == 0, f'{src} exit {run.returncode}: {(run.stdout + run.stderr)[-2000:]!r}')
        require(run.stderr == b'', f'{src} unexpected stderr {run.stderr[:1000]!r}')
        lines = run.stdout.decode('utf-8').splitlines()
        require(lines and len(lines) == test['stdout_lines'], f'{src} wrong line count {len(lines)}')
        summaries = [line for line in lines if line.startswith('counts ')]
        require(summaries == [lines[-1]], f'{src} missing or duplicate counts')
        counts = json.loads(lines[-1][7:], object_pairs_hook=unique)
        require(isinstance(counts, dict) and counts and counts == test['counts'] and
                all(type(n) is int and n > 0 for n in counts.values()), f'{src} wrong counts {counts}')
        digest = sha256(run.stdout).hexdigest()
        require(digest == test['stdout_sha256'], f'{src} unexpected stdout SHA-256 {digest}')
        print(f'{src} exit {run.returncode}, {len(lines)} lines, SHA-256 {digest}', flush=True)
        print(lines[-1], flush=True)
    require(not remaining, f'untested companions {remaining}')


def main():
    require(len(sys.argv) == 1, 'usage: python3 -I -B ci/verify.py')
    require(ROOT == Path(__file__).resolve().parents[1], 'run from the checkout root')
    files, manifest = integrity()
    try:
        require(Path('lean-toolchain').read_bytes() == (PIN + '\n').encode(), 'wrong Lean pin')
        contract = json.loads(Path(CONTRACT).read_text(), object_pairs_hook=unique)
        require(contract.keys() == {'proofs', 'smoke'}, 'invalid contract keys')
        proofs = contract['proofs']
        require(isinstance(proofs, dict) and set(proofs) == {f for f in files if f.endswith('.lean')},
                'proofs must enumerate every Lean source exactly once')
        sources = {f for f in files if f.endswith(('.py', '.cpp'))} - {'ci/verify.py'}
        with tempfile.TemporaryDirectory() as scratch:
            temp = Path(scratch)
            compile_proofs(proofs, temp)
            smoke(contract['smoke'], sources, temp)
    finally:
        require(integrity() == (files, manifest), 'checkout file list or manifest changed')


if __name__ == '__main__':
    main()
