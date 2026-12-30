"""Exact finite checks for GroupedTransfer.lean and the proof note's length table."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys


ALPHABETS = (2, 3, 4)
BLOCK_SHAPES = ((3, 2, 1), (3, 2, 2), (3, 2, 3), (4, 3, 2), (4, 3, 3), (4, 2, 4))
COVERS = ((6, 3, 1), (6, 3, 2), (7, 3, 2), (8, 4, 2),
          (8, 4, 3), (9, 4, 3), (10, 5, 3), (10, 5, 4))
COMPARISONS = ((20, 1), (30, 2), (60, 4), (100, 5), (200, 6), (500, 7), (1000, 8))


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def words(q, size):
    require(q in ALPHABETS and size >= 1, f'invalid alphabet or width {q}, {size}')
    return [''.join(w) for w in product('0123'[:q], repeat=size)]


def check_shifts(q, r, counts):
    tails = words(q, r)
    size = q ** r
    require(len(tails) == size, f'wrong digit count for {q=}, {r=}')
    images = 0
    # s=0 is an identity check, separate from the lemma's 1 <= s < r.
    # In particular r=1 still exercises every digit, but has no internal shift.
    for s in range(r):
        lo, hi = q ** (r - s), q ** s
        seen = set()
        for i, tail in enumerate(tails):
            j = (i + 1) % size
            value = (i % lo) * hi + j // lo
            if value != int(tail[s:] + tails[j][:s], q) or (s == 0 and value != i):
                raise SystemExit(f'digit mismatch {q=} {r=} {s=} {i=}')
            seen.add(value)
        require(seen == set(range(size)), f'non-bijection {q=} {r=} {s=}')
        if s == 0:
            identities = len(seen)
        else:
            images += len(seen)
            counts['internal_shifts'] += 1
    require(images == (r - 1) * size, f'incomplete shifts {q=} {r=}')
    counts.update(pairs=1, identities=identities, images=images)
    print(f'shift {q=} {r=} identities={identities} internal={r-1} images={images}')


def build_block(prefix, tails):
    return ''.join(prefix + tail for tail in tails) + prefix + tails[0][:-1]


def rotation_starts(q, n, r):
    """Construct the witness i*n+t from the two cases of rot_word_in_groupedBlock."""
    require(1 <= r <= n, f'invalid {n=} {r=}')
    starts = []
    for tau in range(q ** r):
        for t in range(n):
            if t <= n - r:
                i = tau
            else:
                # Match the suffix and undo the successor's carry into the prefix.
                s = t - (n - r)
                base = q ** (r - s)
                high, low = divmod(tau, base)
                i = ((high - int(low + 1 == base)) % (q ** s)) * base + low
            starts.append(i * n + t)
    require(sorted(starts) == list(range(q ** r * n)), f'incomplete starts {q=} {n=} {r=}')
    return starts


def check_rotations(sequence, offset, prefix, tails, starts):
    """Check every rotation at its actual non-wrapping position within this block."""
    n = len(prefix) + len(tails[0])
    checked = 0
    for tail in tails:
        word = prefix + tail
        for t in range(n):
            start = offset + starts[checked]
            if sequence[start:start + n] != word[t:] + word[:t]:
                raise SystemExit(f'rotation mismatch {prefix=} {tail=} {t=} {start=}')
            checked += 1
    require(checked == len(starts), f'incomplete rotations {prefix=}')
    return checked


def check_blocks(q, k, width, r, counts):
    n = k + width + r
    tails = words(q, r)
    starts = rotation_starts(q, n, r)
    length = (q ** r + 1) * n - 1
    blocks = rotations = 0
    # Each prefix splits uniquely as c of length k followed by w of length width.
    for prefix in words(q, k + width):
        block = build_block(prefix, tails)
        require(len(block) == length, f'wrong block length {prefix=} {q=} {r=}')
        rotations += check_rotations(block, 0, prefix, tails, starts)
        blocks += 1
    require(blocks == q ** (k + width) and rotations == n * q ** n,
            f'incomplete block sweep {q=} {k=} {width=} {r=}')
    counts.update(shapes=1, blocks=blocks, rotations=rotations)
    print(f'block {q=} {k=} width={width} {r=} {n=} {blocks=} {rotations=} '
          f'length={length} overhead={Fraction(length, q ** r * n)}')


def necklace_count(d):
    # Rotation by j fixes exactly the words constant on each of its gcd(d,j) cycles.
    require(d > 0, f'invalid necklace length {d}')
    count, remainder = divmod(sum(2 ** gcd(d, j) for j in range(d)), d)
    require(remainder == 0, f'nonintegral necklace count {d=}')
    return count


def rotations(word):
    return (word[j:] + word[:j] for j in range(len(word)))


def chp_unavoidable(d):
    necklaces = sorted({min(rotations(w)) for w in words(2, d)})
    result = []
    for w in necklaces:
        # Use the first Lyndon prefix whose full repeats leave a shorter remainder.
        for size in range(1, d + 1):
            prefix = w[:size]
            if all(prefix < prefix[j:] + prefix[:j] for j in range(1, size)):
                end = size
                while w[end:end + size] == prefix:
                    end += size
                if d - end < size:
                    result.append(w[end:] + w[:end])
                    break
        else:
            raise SystemExit(f'no CHP decomposition for {w}')
    require(len(set(result)) == necklace_count(d) == len(necklaces) and
            [min(rotations(w)) for w in result] == necklaces, f'bad representatives {d=}')
    return result


def vt_sizes(k):
    """Count binary VT classes exactly, including the empty prefix in residue zero."""
    require(k > 0, f'invalid code length {k}')
    sizes = [1] + [0] * k
    for i in range(1, k + 1):
        # Appending 0 preserves the syndrome. Appending 1 adds i modulo k+1.
        sizes = [sizes[s] + sizes[(s - i) % (k + 1)] for s in range(k + 1)]
        require(sum(sizes) == 2 ** i, f'VT count mismatch {k=} {i=}')
    return sizes


def deletions(word):
    return (word[:i] + word[i + 1:] for i in range(len(word)))


def smallest_vt(k):
    classes = [[] for _ in range(k + 1)]
    for word in words(2, k):
        syndrome = sum(i for i, bit in enumerate(word, 1) if bit == '1') % (k + 1)
        classes[syndrome].append(word)
    sizes = vt_sizes(k)
    require(list(map(len, classes)) == sizes, f'VT histogram mismatch {k=}')
    syndrome = sizes.index(min(sizes))
    code = classes[syndrome]
    require({y for c in code for y in deletions(c)} == set(words(2, k - 1)),
            f'incomplete VT deletion cover {k=} {syndrome=}')
    return syndrome, code


def check_cover(n, m, r, counts):
    require(1 <= r < m < n - 1, f'invalid deletion case {n=} {m=} {r=}')
    prefixes = chp_unavoidable(m - r)
    syndrome, code = smallest_vt(n - m)
    targets = set(words(2, n - 1))
    for y in targets:
        require(any(rot[:m - r] in prefixes for rot in rotations(y)),
                f'missing cyclic prefix {n=} {m=} {r=} {y=}')
    groups = [c + w for w in prefixes for c in code]
    tails = words(2, r)
    length = (2 ** r + 1) * n - 1
    sequence = ''.join(build_block(p, tails) for p in groups)
    require(len(sequence) == length * len(prefixes) * len(code), 'grouped length mismatch')
    starts = rotation_starts(2, n, r)
    rotations_checked = sum(check_rotations(sequence, g * length, p, tails, starts)
                            for g, p in enumerate(groups))
    require(rotations_checked == len(groups) * n * 2 ** r, 'missing grouped rotations')

    # Include starts crossing the final boundary, and all deletions even after
    # a target has appeared. Only the resulting target set is deduplicated.
    cyclic = sequence + sequence[:n - 1]
    covered = set()
    events = 0
    for start in range(len(sequence)):
        for y in deletions(cyclic[start:start + n]):
            covered.add(y)
            events += 1
    require(events == len(sequence) * n and covered == targets and len(targets) == 2 ** (n - 1),
            f'cover mismatch {n=} {m=} {r=} {events=} targets={len(covered)}')
    baseline = (2 * n - 1) * len(chp_unavoidable(m)) * len(code)
    counts.update(covers=1, groups=len(groups), grouped_rotations=rotations_checked,
                  cyclic_windows=len(sequence), deletions=events, targets=len(covered))
    print(f'cover {n=} {m=} {r=} Q={len(prefixes)} VT={syndrome} C={len(code)} '
          f'groups={len(groups)} rotations={rotations_checked} length={len(sequence)} '
          f'{events=} targets={len(covered)} ratio={Fraction(n * len(sequence), 2 ** n)} '
          f'{baseline=} baseline_ratio={Fraction(n * baseline, 2 ** n)}')


def interval(numerator, denominator):
    """An outward enclosure to four decimal places, using only integer operations."""
    require(numerator > 0 and denominator > 0, 'invalid comparison ratio')
    lo, rem = divmod(numerator * 10000, denominator)
    hi = lo + int(rem != 0)
    return f'[{lo // 10000}.{lo % 10000:04d}, {hi // 10000}.{hi % 10000:04d}]'


def comparison_row(n, r):
    m = n // 2
    require(1 <= r < m < n - 1, f'invalid table case {n=} {r=}')
    sizes = vt_sizes(n - m)
    size = min(sizes)
    grouped = ((2 ** r + 1) * n - 1) * necklace_count(m - r) * size
    baseline = (2 * n - 1) * necklace_count(m) * size
    require(0 < grouped < baseline, f'length comparison failed {n=} {r=}')
    # Bind the full integers in CI even when a change would not affect a decimal.
    print(f'length {n=} {m=} {r=} C={size} grouped={grouped} baseline={baseline}')
    return (f'| {n} | {r} | {sizes.index(size)} | {interval(n * grouped, 2 ** n)} | '
            f'{interval(n * baseline, 2 ** n)} | {interval(baseline, grouped)} |')


def check_table(counts):
    rows = [comparison_row(n, r) for n, r in COMPARISONS]
    note = Path(__file__).with_name('PROOF_BD_LE_4.md').read_text(encoding='utf-8')
    separator = '| ---: | ---: | ---: | ---: | ---: | ---: |'
    require(note.count(separator) == 1, 'missing or duplicate comparison table')
    recorded = note.split(separator)[1].strip().split('\n\n')[0].splitlines()
    require(recorded == rows, 'proof note differs from computed rows:\n' + '\n'.join(rows))
    counts['comparisons'] = len(rows)
    print(*rows, sep='\n')


def main():
    require(len(sys.argv) == 1, 'usage: python3 -I -B verify_theorem.py')
    for cases in (ALPHABETS, BLOCK_SHAPES, COVERS, COMPARISONS):
        require(len(set(cases)) == len(cases), f'duplicate parameters in {cases}')
    counts = Counter()
    for q in ALPHABETS:
        for r in range(1, 9):
            check_shifts(q, r, counts)
        for shape in BLOCK_SHAPES:
            check_blocks(q, *shape, counts)
    for case in COVERS:
        check_cover(*case, counts)
    check_table(counts)
    require(counts['pairs'] == 24 and counts['internal_shifts'] == 84 and
            counts['shapes'] == 18 and counts['covers'] == 8 and counts['comparisons'] == 7,
            f'incomplete sweep {counts}')
    print('counts', json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
