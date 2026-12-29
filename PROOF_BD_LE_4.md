# Halving the Transfer Constant for Covering Sequences: $B_D \le 4$

This note proves a factor-of-2 improvement over Theorem 3 and Corollary 5 of Pham, Ta, and Vu, *Covering Sequences for Insertions or Deletions* (`arXiv:2612.22538`, Dec 2026), and over the open bound `[1, 8]` formalized in `google-deepmind/formal-conjectures#12811`.

## Main Theorem

For every fixed alphabet size $q \ge 2$, radius $R \ge 1$, and model $\star \in \{\mathrm{I}, \mathrm{D}\}$ (and also for the Hamming model), let $M_\star(n, R)$ be the minimum length of a cyclic $\star$-covering sequence of order $n$ and radius $R$, and let $K_\star(k, R)$ be the minimum size of an ordinary $\star$-covering code of length $k$ and radius $R$.

**Theorem (Grouped Transfer Bound).**
Let $\Sigma = \{0, 1, \dots, q-1\}$, and let $r \ge 1$ and $m > r$ with $m < n - R$. For any prefix set $Q \subseteq \Sigma^{m-r}$ and any $\star$-covering code $C \subseteq \Sigma^{n-m}$ of radius $R$, there exists a $\star$-covering sequence of order $n$ and radius $R$ of length
$$
\bigl((q^r + 1) n - 1\bigr) |Q| |C|.
$$
In particular, with $N(m-r)$ the number of $q$-ary necklaces of length $m-r$,
$$
M_\star(n, R) \le \bigl((q^r + 1) n - 1\bigr) N(m-r) K_\star(n-m, R).
$$

**Corollary.**
For every fixed $q \ge 2$, $R \ge 1$, and $\star \in \{\mathrm{I}, \mathrm{D}\}$ (and Hamming),
$$
A_\star \le B_\star \le (R+1)\left(1 + \frac{1}{R}\right)^R A_\star,
$$
where $A_\star = \limsup_{k \to \infty} k^R K_\star(k, R) / q^k$ and $B_\star = \limsup_{n \to \infty} n^R M_\star(n, R) / q^n$.
This improves Corollary 5 of `arXiv:2612.22538` by an exact factor of $2$ for every $q$, $R$, and model.

For the binary single-deletion case ($q = 2, R = 1$), since $A_D = 1$, this gives
$$
1 \le B_D \le 4,
$$
halving the previous upper bound $B_D \le 8$ from `arXiv:2612.22538` Section 6 (`FC#12811`). Moreover, with $Q$ chosen as the Champarnaud-Hansel-Perrin unavoidable set (or the prenecklace set) and $C$ as a smallest binary VT class, the construction is completely explicit and retains polynomial-time encoding and decoding.

## Proof

Let $M = q^r$. Order all words of $\Sigma^r$ lexicographically as $\tau_0, \tau_1, \dots, \tau_{M-1}$, so that $\tau_i$ is the $r$-digit base-$q$ representation of $i \in \{0, \dots, M-1\}$.

**Lemma (Base-$q$ Shifted-Permutation Lemma).**
For every $s \in \{1, \dots, r-1\}$, the map $\phi_s : \{0, \dots, M-1\} \to \Sigma^r$ sending $i$ to the concatenation of the last $r - s$ digits of $\tau_i$ and the first $s$ digits of $\tau_{(i+1) \bmod M}$ is a bijection onto $\Sigma^r$.

*Proof of Lemma.*
Write $i = a \cdot q^{r-s} + b$ with $a \in \{0, \dots, q^s - 1\}$ and $b \in \{0, \dots, q^{r-s} - 1\}$.
- The last $r - s$ base-$q$ digits of $i$ are the base-$q$ representation of $b$.
- For $(i + 1) \bmod q^r$, the quotient upon dividing by $q^{r-s}$ (i.e., its first $s$ base-$q$ digits) is:
  - $a$ if $b < q^{r-s} - 1$, and
  - $(a + 1) \bmod q^s$ if $b = q^{r-s} - 1$.

Thus, in terms of $(b, a) \in \mathbb{Z}_{q^{r-s}} \times \mathbb{Z}_{q^s}$, the map is $(b, a) \mapsto (b, a + \mathbf{1}[b = q^{r-s}-1] \bmod q^s)$. This is manifestly a bijection (its inverse subtracts $\mathbf{1}[b = q^{r-s}-1] \bmod q^s$ from the second coordinate). $\square$

**Block Construction.**
For each pair $(w, c) \in Q \times C$, write $p = cw \in \Sigma^{n-r}$, and form the block
$$
B_r(w, c) = (p \tau_0)(p \tau_1) \cdots (p \tau_{M-1}) \, p \, 0^{r-1},
$$
where $0^{r-1} = \mathrm{pref}_{r-1}(\tau_0)$. The length of $B_r(w, c)$ is
$$
M \cdot n + (n - r) + (r - 1) = (q^r + 1) n - 1.
$$
Concatenate the blocks $B_r(w, c)$ over all $(w, c) \in Q \times C$ in any order to form the cyclic sequence $S$.

**Coverage Proof.**
First, we claim that for every $(w, c) \in Q \times C$, every $\tau \in \Sigma^r$, and every $t \in \{0, \dots, n-1\}$, the length-$n$ rotation $\mathrm{rot}_t(p\tau)$ occurs as a (non-cyclic) length-$n$ window of $B_r(w, c)$.
- Case 1: $0 \le t \le n - r$. Let $i$ be such that $\tau_i = \tau$. Inside $B_r(w, c)$, the block $p \tau_i$ is immediately followed by $p$ (either the start of $p \tau_{i+1}$ if $i < M - 1$, or the appended $p$ if $i = M - 1$). Since $t \le n - r = |p|$, the length-$n$ window starting at offset $t$ inside $p \tau_i$ equals $\mathrm{rot}_t(p \tau_i)$.
- Case 2: $n - r + 1 \le t \le n - 1$. Write $t = n - r + s$ with $1 \le s \le r - 1$. Let $\tau' \in \Sigma^r$ be the word we want to match, and write $\tau' = \tau'_1 \tau'_2$ with $|\tau'_1| = s$ and $|\tau'_2| = r - s$. Then $\mathrm{rot}_t(p \tau') = \tau'_2 \, p \, \tau'_1$. By the Shifted-Permutation Lemma, there exists $i \in \{0, \dots, M-1\}$ such that $\phi_s(i) = \tau'_2 \tau'_1$, i.e., the last $r - s$ symbols of $\tau_i$ equal $\tau'_2$ and the first $s$ symbols of $\tau_{(i+1) \bmod M}$ equal $\tau'_1$. In $B_r(w, c)$, the block $p \tau_i$ is immediately followed by $p \, \mathrm{pref}_{r-1}(\tau_{(i+1) \bmod M})$ (since for $i = M - 1$, the appended suffix is $p \, 0^{r-1} = p \, \mathrm{pref}_{r-1}(\tau_0)$). Since $s \le r - 1$, the length-$n$ window starting at offset $t = n - r + s$ inside $p \tau_i$ is exactly $\tau'_2 \, p \, \tau'_1 = \mathrm{rot}_t(p \tau')$.

Now let $y \in \Sigma^{n \pm R}$ be any target. Since $|y| \ge n - R > m > m - r$ and $Q$ is a prefix set of length $m - r$, some rotation $y' = \mathrm{rot}_j(y)$ begins with a word $w \in Q$. Write $y' = w \tau v$ with $\tau \in \Sigma^r$ and $v \in \Sigma^{(n-m) \pm R}$. Since $C$ is a $\star$-covering code of length $n - m$ and radius $R$, there exists $c \in C$ covering $v$. Prepending $w\tau$ preserves coverage, so $w\tau c$ covers $y'$. By Corollary 2 (rotation property) of `arXiv:2612.22538`, some rotation of $w\tau c$ covers $y$. Since every rotation of $w\tau c$ is a rotation of $cw\tau = p\tau$, it appears as a length-$n$ window inside $B_r(w, c) \subseteq S$. Hence $S$ is a $\star$-covering sequence of order $n$ and radius $R$.

**Asymptotic Bound.**
Fix $\alpha = 1 / (R + 1)$, set $m = \lfloor \alpha n \rfloor$, $k = n - m$, and $r = \lceil \log_q n \rceil$ (so $q^r \ge n$ and $r = o(n)$). Choose $Q$ of size $N(m - r)$ (by Lemma 3 of `arXiv:2612.22538`) and $C$ of size $K_\star(k, R)$. Then
$$
\frac{n^R M_\star(n, R)}{q^n}
\le \frac{(q^r + 1) n - 1}{q^r n} \cdot \frac{(m - r) N(m - r)}{q^{m-r}} \cdot \frac{n}{m - r} \cdot \left(\frac{n}{k}\right)^R \cdot \frac{k^R K_\star(k, R)}{q^k}.
$$
As $n \to \infty$:
- $\frac{(q^r + 1)n - 1}{q^r n} \le 1 + \frac{1}{n} \to 1$,
- $\frac{(m - r) N(m - r)}{q^{m-r}} \to 1$,
- $\frac{n}{m - r} \to \frac{1}{\alpha}$,
- $\left(\frac{n}{k}\right)^R \to \frac{1}{(1-\alpha)^R}$.

Taking $\limsup_{n \to \infty}$ gives
$$
B_\star \le \frac{1}{\alpha (1 - \alpha)^R} A_\star = (R + 1)\left(1 + \frac{1}{R}\right)^R A_\star.
$$
At $q = 2, R = 1, A_D = 1$, this gives $B_D \le 4$. $\square$

## Computational Verification

Verified by `verify_theorem.py`:
- Shifted-Permutation Lemma verified exhaustively for `q = 2` (`r = 1..8`), `q = 3` (`r = 1..5`), `q = 4` (`r = 1..4`).
- Full non-cyclic all-rotations property of $B_r(w, c)$ verified directly for `(k, |w|, r) in {(3,2,1), (3,2,2), (3,2,3), (4,3,2), (4,3,3), (4,2,4)}`.
- Full binary single-deletion covering verified exhaustively on all $2^{n-1}$ targets for `(n, m, r) in {(6,3,1), (6,3,2), (7,3,2), (8,4,2), (8,4,3), (9,4,3), (10,5,3), (10,5,4)}`.
- Numerical length ratio $n|S|/2^n$ (with CHP unavoidable set and smallest binary VT code) beats PTV already at `n = 20`:
  - `n = 20` (`r = 1`): `6.2855` vs PTV `7.4787` (`1.190x`)
  - `n = 30` (`r = 2`): `5.3883` vs PTV `7.4002` (`1.373x`)
  - `n = 60` (`r = 4`): `4.7416` vs PTV `7.6777` (`1.619x`)
  - `n = 100` (`r = 5`): `4.4921` vs PTV `7.8039` (`1.737x`)
  - `n = 200` (`r = 6`): `4.2787` vs PTV `7.9010` (`1.847x`)
  - `n = 500` (`r = 7`): `4.1308` vs PTV `7.9602` (`1.927x`)
  - `n = 1000` (`r = 8`): `4.0728` vs PTV `7.9800` (`1.959x`)
