> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Grouped transfer for covering sequences

**The Lean result is a window theorem.** For $q \ge 2$ and $1 \le r \le n$, `GroupedTransfer.grouped_transfer_windows` locates every requested rotation within the first $G((q^r+1)n-1)$ symbols of a concatenation of $G$ grouped blocks. The [proof note](PROOF_BD_LE_4.md) uses this result to derive $1 \le B_D \le 4$ for binary single deletion.

## Verify locally

Run from the checkout root with Lean 4.37.1, Python 3.8+ and a strict SHA-256 checker.

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) verifies the complete [manifest](SHA256SUMS.txt) before and after execution. It compiles [GroupedTransfer.lean](GroupedTransfer.lean) and [ci/Statements.lean](ci/Statements.lean) in a temporary directory with `-DautoImplicit=false -DwarningAsError=true`. The second module checks the eight theorem signatures and four indexing definitions. The [contract](ci/contract.json) lists all 70 core and 12 checking theorems, including generated proofs, and the exact transitive axioms of each. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The gate runs [verify_theorem.py](verify_theorem.py) in isolated Python, checks rejection of extra arguments, and requires exit zero for the full sweep, empty stderr, the exact counts and the complete stdout SHA-256. No C++ source is present. The [workflow](.github/workflows/lean-and-companion-ci.yml) uses a self-hosted runner and bypasses package installation when Lean 4.37.1 is on PATH.

## What Lean proves

For an arbitrary prefix $p$ of length $n-r$, enumerate $M=q^r$ tails $\tau_i$ in base-$q$ order. Use the block

$$
(p\tau_0)(p\tau_1)\cdots(p\tau_{M-1})\,p\,0^{r-1}.
$$

The window for tail $\tau$ and rotation $0 \le t < n$ starts at $in+t$. For $t\le n-r$, $i$ is the index of $\tau$. Otherwise $s=t-(n-r)$ is an internal shift. Keep the last $r-s$ digits of $\tau$ and subtract the carry from its high part modulo $q^s$. This makes the successor of $i$ supply the required first $s$ digits, including wraparound to zero.

`shifted_perm_surj` and `shifted_perm_digits` supply the existence result. `rot_word_in_groupedBlock` bounds the entire window inside one block. The concatenation theorem gives a non-cyclic window for each $g<G$, $\tau<q^r$, $t<n$. These are indexed requests and equal words can recur. The definitions use natural-number indices and allow arbitrary natural values in the prefix. The application takes symbols in the alphabet and $p=cw$.

## What Python checks

The [parameter lists and comparison table](PROOF_BD_LE_4.md#finite-checks) specify the finite scope. To run just these checks, use `python3 -I -B verify_theorem.py`.

| Sweep | Work per run |
| --- | --- |
| Shift maps for $q=2,3,4$ and $1\le r\le8$ | All 649,592 inputs across 84 internal shifts, plus 97,730 identity inputs. For $r=1$ only the identity applies. |
| Six block shapes for each of the three alphabets | Every prefix and tail, 46,184 blocks and 25,453,082 non-cyclic windows. The exact length factor is $((q^r+1)n-1)/(q^r n)$. |
| Eight binary deletion cases at $6\le n\le10$ | Check prefix and smallest VT class choices, then 4,528 grouped rotations, 5,024 cyclic starts, 46,402 deletions and 1,664 case–target pairs. |
| Seven fixed length comparisons from $n=20$ to $1000$ | Compute necklace counts and VT class sizes, compare integer lengths, and check outward-rounded table entries. At $n=20$ the lengths are 329,220 and 391,716. |

The two branches for rotation starts both check the literal window. There is no pruning or floating-point acceptance test. Each cyclic start contributes all $n$ deletions, even after full coverage has been reached.

## Paper result

For fixed $q\ge 2$, $R\ge 1$ and insertion, deletion or Hamming coverage, let $A_\star$ and $B_\star$ be the normalized limsups for code size and sequence length defined in the note. The paper argument derives

$$
A_\star \le B_\star \le (R+1)(1+1/R)^R A_\star.
$$

The reduction uses prefix sets and rotation of coverage, with $m=\lfloor n/(R+1)\rfloor$ and $r=\lceil\log_q n\rceil$ for sufficiently large $n$. The binary conclusion uses $A_D=1$. These inputs and the limiting argument are outside the Lean and Python checks. The length comparisons use fixed parameters and make no optimality claim.

## Author

[@staccoverflow](https://x.com/staccoverflow)
