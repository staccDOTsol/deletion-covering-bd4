# P1 backfill for deletion-covering-bd4

The local audit identified this checkout at `87fc7447d1a6635f9d92a7797b30f95026394880`. The starting Lean and Python digests matched the deletion entry in `AUDIT_AND_PLAN.md`. The only companion is `verify_theorem.py`. There are no C++ translation units. The gate retains `g++ -std=c++17 -O2 -Wall -Wextra -Werror` for C++ companions.

## Scope and evidence

| Check | Observed work |
| --- | --- |
| Lean 4.37.1 | 70 core theorem declarations including 62 generated helpers, plus 12 named checks for eight signatures and four definitions. Exact transitive axiom sets matched. |
| Shifted permutations | 24 pairs at q = 2, 3, 4 and r = 1 through 8. All 649,592 images across 84 internal shifts, plus 97,730 identity inputs. At r = 1 there is no internal shift. |
| Non-cyclic blocks | All 46,184 prefixes across 18 alphabet and shape combinations. All 25,453,082 rotations checked at their constructed starts. Length factors include the final subtraction of one. |
| Binary deletion | Eight triples from the [proof note](PROOF_BD_LE_4.md#finite-checks). Verified prefix witnesses, VT histograms, smallest-class deletion coverage and 4,528 rotations in 66 concatenated blocks. All 5,024 cyclic starts yielded 46,402 deletion events covering 1,664 case–target pairs. |
| Length comparison | Seven rows recomputed by integer arithmetic and checked against the proof note. At n = 20 the smallest VT class has 93 words. The former figures match the class average 1024/11. The corrected lengths are 329,220 and 391,716. |

The proof source changed only in comments. Lean proves shifted surjectivity and bounded non-cyclic windows. The covering reduction, prefix-set existence, coding-theory input and asymptotic result remain paper arguments. The large comparisons compute lengths for fixed choices without enumerating those sequences or establishing optimality.

## Local validation

**Passed locally on 2026-12-30.** `python3 -I -B ci/verify.py` exited 0 on macOS arm64 with Python 3.14.8 and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`). Strict SHA-256 verification covered all 11 listed files before and after execution. The gate built both modules in fresh storage with `-DautoImplicit=false -DwarningAsError=true` and matched the [contract](ci/contract.json). The companion produced 65 lines and 6,329 bytes on stdout with empty stderr. Its SHA-256 was `a094c5b4b53849ac469b06c474281259c874f0fd4d932040b46d64e6897b5aec`.

Both entry points rejected extra arguments. An optimized Python run produced identical bytes. Temporary negative tests rejected an extra theorem hypothesis, an omitted internal shift, truncated final padding, a skipped cyclic start, a zero denominator, a changed count and a stale table entry. The gate also rejected an unlisted file, a stale checksum, a duplicate manifest entry and a custom axiom with a refreshed manifest.

The workflow parsed locally. Its toolchain step used Lean 4.37.1 on PATH without invoking apt-get. The Linux installation fallback and hosted Actions job were not run. No push, runner registration or external repository settings change was made.
