> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Grouped Transfer Bound for Covering Sequences ($B_D \le 4$)

This repository proves a factor-of-2 improvement over Theorem 3 and Corollary 5 of Pham, Ta, and Vu, *Covering Sequences for Insertions or Deletions* (`arXiv:2612.22538`, Dec 2026), and over the open bound `1 <= B_D <= 8` tracked in `google-deepmind/formal-conjectures#12811`.

## Main Result

For every fixed alphabet size $q \ge 2$, radius $R \ge 1$, and model $\star \in \{\mathrm{I}, \mathrm{D}\}$ (and Hamming):
$$
A_\star \le B_\star \le (R + 1)\left(1 + \frac{1}{R}\right)^R A_\star,
$$
where $A_\star = \limsup_{k \to \infty} k^R K_\star(k, R) / q^k$ and $B_\star = \limsup_{n \to \infty} n^R M_\star(n, R) / q^n$. This cuts the transfer factor of Corollary 5 in `arXiv:2612.22538` exactly in half.

For the binary single-deletion case ($q = 2, R = 1$), since $A_D = 1$:
$$
1 \le B_D \le 4
$$
(down from $1 \le B_D \le 8$). The construction is completely explicit and preserves polynomial-time encoding and decoding.

## Key Idea

For $r \ge 1$, $M = q^r$, let $\tau_0, \dots, \tau_{M-1}$ be $\Sigma^r$ in lexicographic (base-$q$ counting) order. For each pair $(w, c) \in Q \times C$ (with $Q \subseteq \Sigma^{m-r}$ a prefix set and $C \subseteq \Sigma^{n-m}$ a radius-$R$ $\star$-covering code) and $p = cw \in \Sigma^{n-r}$, form the block
$$
B_r(w, c) = (p\tau_0)(p\tau_1)\cdots(p\tau_{M-1}) \, p \, 0^{r-1}
$$
of length $(q^r + 1)n - 1$. By the Base-$q$ Shifted-Permutation Lemma, every rotation $t \in \{0, \dots, n-1\}$ of every $p\tau$ ($\tau \in \Sigma^r$) occurs as a contiguous non-cyclic length-$n$ window inside $B_r(w, c)$. Setting $m = \lfloor n/(R+1) \rfloor$ and $r = \lceil \log_q n \rceil$ drives the overhead factor $(q^r + 1)/q^r \to 1$.

## Files

- `GroupedTransfer.lean`: Standalone zero-Mathlib Lean 4.37.1 proof of the Base-$q$ Shifted-Permutation Lemma (`shifted_perm_surj`, `shifted_perm_digits`), the all-rotations block theorem (`rot_word_in_groupedBlock`), and the concatenated grouped transfer theorem (`grouped_transfer_windows`). Zero `sorry`, zero `native_decide`, zero warnings, only standard axioms `[propext, Classical.choice, Quot.sound]`.
- `PROOF_BD_LE_4.md`: Complete proof note including the asymptotic derivation and numerical comparison table (beating `arXiv:2612.22538` already at $n = 20$: `6.2855` vs `7.4787`).
- `verify_theorem.py`: Exhaustive Python verifier checking the bijection lemma (`q = 2..4`), non-cyclic block rotations, and full binary single-deletion covering for `n = 6..10`.
- `SHA256SUMS.txt`: Checksums for all files.

## Verification

```bash
lean -DautoImplicit=false GroupedTransfer.lean
python3 verify_theorem.py
sha256sum -c SHA256SUMS.txt
```

## Author

`@staccoverflow` (https://x.com/staccoverflow)

## Scope Note

`GroupedTransfer.lean` proves the complete combinatorial core (all $G \cdot q^r \cdot n$ rotations appear as contiguous non-cyclic length-$n$ windows of the concatenated sequence of length $G((q^r + 1)n - 1)$) with zero Mathlib dependencies. The asymptotic limit derivation $B_\star \le (R+1)(1+1/R)^R A_\star$ and the reduction from prefix set + covering code coverage are given in `PROOF_BD_LE_4.md`.
