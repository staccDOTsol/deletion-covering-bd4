# Halving the Transfer Constant for Covering Sequences: $B_D \le 4$

This note gives the paper argument for the transfer bound, using the prefix-set and rotation results of Pham, Ta, and Vu, *Covering Sequences for Insertions or Deletions* (arXiv:2612.22538). The Lean proof covers shifted surjectivity and the bounded window witnesses. The passage from windows to covering codes, the cited results, and the limit argument are outside Lean.

## Main Theorem

For every fixed alphabet size $q \ge 2$, radius $R \ge 1$, and model $\star \in \{\mathrm{I}, \mathrm{D}\}$ (and also for the Hamming model), let $M_\star(n, R)$ be the minimum length of a cyclic $\star$-covering sequence of order $n$ and radius $R$, and let $K_\star(k, R)$ be the minimum size of an ordinary $\star$-covering code of length $k$ and radius $R$.

A codeword of length $k$ covers a target obtained by $R$ insertions, by $R$ deletions, or by at most $R$ substitutions, respectively. A covering code covers every target of the corresponding length. A covering sequence uses its cyclic windows as codewords. Here a prefix set of width $d$ must meet a rotation of every target as a length-$d$ prefix.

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

For the binary single-deletion case ($q = 2, R = 1$), using the external coding-theory input $A_D = 1$, this gives
$$
1 \le B_D \le 4,
$$
halving the previous upper bound $B_D \le 8$ from `arXiv:2612.22538` Section 6 (`FC#12811`). For finite binary examples we use the Champarnaud–Hansel–Perrin (CHP) prefix construction and a smallest Varshamov–Tenengolts (VT) syndrome class. The finite checks below do not establish a general encoding or decoding complexity bound.

## Proof

Let $M = q^r$. Order all words of $\Sigma^r$ lexicographically as $\tau_0, \tau_1, \dots, \tau_{M-1}$, so that $\tau_i$ is the $r$-digit base-$q$ representation of $i \in \{0, \dots, M-1\}$.

**Lemma (Base-$q$ Shifted-Permutation Lemma).**
For every $s \in \{1, \dots, r-1\}$, the map $\phi_s : \{0, \dots, M-1\} \to \Sigma^r$ sending $i$ to the concatenation of the last $r - s$ digits of $\tau_i$ and the first $s$ digits of $\tau_{(i+1) \bmod M}$ is a bijection onto $\Sigma^r$.

*Proof of Lemma.*
Write $i = a \cdot q^{r-s} + b$ with $a \in \{0, \dots, q^s - 1\}$ and $b \in \{0, \dots, q^{r-s} - 1\}$.
- The last $r - s$ base-$q$ digits of $i$ are the base-$q$ representation of $b$.
- For $(i + 1) \bmod q^r$, the quotient upon dividing by $q^{r-s}$ (i.e., its first $s$ base-$q$ digits) is given by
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

Now let $y$ be any target of length $n+\delta$, where $\delta$ is $R$ for insertion, $-R$ for deletion, and $0$ for Hamming. Since $|y| \ge n - R > m > m - r$ and $Q$ is a prefix set of length $m - r$, some rotation $y' = \mathrm{rot}_j(y)$ begins with a word $w \in Q$. Write $y' = w \tau v$ with $\tau \in \Sigma^r$ and $v \in \Sigma^{n-m+\delta}$. Since $C$ is a $\star$-covering code of length $n - m$ and radius $R$, there exists $c \in C$ covering $v$. Prepending $w\tau$ preserves coverage, so $w\tau c$ covers $y'$. By the rotation property (Corollary 2 of arXiv:2612.22538 for indels, simultaneous rotation for Hamming), some rotation of $w\tau c$ covers $y$. Since every rotation of $w\tau c$ is a rotation of $cw\tau = p\tau$, it appears as a length-$n$ window inside $B_r(w, c) \subseteq S$. Hence $S$ is a $\star$-covering sequence of order $n$ and radius $R$.

**Asymptotic Bound.**
A cyclic sequence of length $l$ yields at most $l$ distinct windows. Thus $K_\star(n,R)\le M_\star(n,R)$ and $A_\star\le B_\star$.

Fix $\alpha = 1 / (R + 1)$, set $m = \lfloor \alpha n \rfloor$, $k = n - m$, and $r = \lceil \log_q n \rceil$ (so $q^r \ge n$ and $r = o(n)$). Choose $Q$ of size $N(m - r)$ (by Lemma 3 of `arXiv:2612.22538`) and $C$ of size $K_\star(k, R)$. Then
$$
\frac{n^R M_\star(n, R)}{q^n}
\le \frac{(q^r + 1) n - 1}{q^r n} \cdot \frac{(m - r) N(m - r)}{q^{m-r}} \cdot \frac{n}{m - r} \cdot \left(\frac{n}{k}\right)^R \cdot \frac{k^R K_\star(k, R)}{q^k}.
$$
As $n \to \infty$ the first four factors have the following limits.
- $\frac{(q^r + 1)n - 1}{q^r n} \le 1 + \frac{1}{n} \to 1$,
- $\frac{(m - r) N(m - r)}{q^{m-r}} \to 1$,
- $\frac{n}{m - r} \to \frac{1}{\alpha}$,
- $\left(\frac{n}{k}\right)^R \to \frac{1}{(1-\alpha)^R}$.

For the necklace limit, the identity rotation fixes $q^d$ words of length $d=m-r$ and each other rotation fixes at most $q^{d/2}$. Averaging over the rotations gives $1\le dN(d)/q^d\le 1+(d-1)q^{-d/2}$. Since $k\to\infty$, the final factor has limsup at most $A_\star$. Taking $\limsup_{n \to \infty}$ gives
$$
B_\star \le \frac{1}{\alpha (1 - \alpha)^R} A_\star = (R + 1)\left(1 + \frac{1}{R}\right)^R A_\star.
$$
At $q = 2, R = 1, A_D = 1$, this gives $B_D \le 4$. $\square$

## Finite checks

`python3 -I -B verify_theorem.py` runs the following checks from the checkout root.

* For each $q = 2,3,4$ and $r = 1,\ldots,8$, compare the integer map with literal digit slices for every $0 \le i < q^r$ and $1 \le s < r$. Check the image against the entire range. A separate $s=0$ identity check includes $r=1$, which has no internal shifts.
* For the same three alphabets and $(|c|, |w|, r)$ in $(3,2,1), (3,2,2), (3,2,3), (4,3,2), (4,3,3), (4,2,4)$, use every pair $(c,w)$. At each rotation $t \le n-r$ use $i=\tau$. For $t>n-r$ set $s=t-(n-r)$, keep the low $r-s$ digits of $\tau$, and subtract the carry from its high part modulo $q^s$. Check the literal window at $in+t$ against the requested rotation in both cases. The starts must cover $0,\ldots,q^r n-1$ exactly once per block, even if words coincide. Report the exact factor $((q^r+1)n-1)/(q^r n)$.
* For binary deletion at $(n,m,r)$ in $(6,3,1), (6,3,2), (7,3,2), (8,4,2), (8,4,3), (9,4,3), (10,5,3), (10,5,4)$, construct one CHP representative per necklace and check for a rotated prefix on **every** target. Enumerate all VT classes, compare their sizes with the recurrence below, and check deletion coverage by the smallest class, breaking ties by lowest syndrome. Check all rotation witnesses again in the concatenation. Finally compare the outcomes of all single deletions at every cyclic start with the set of all binary words of length $n-1$.

## Length comparisons

For the seven fixed pairs below use $m=k=n/2$. The grouped length is $L=((2^r+1)n-1)N(m-r)|C|$. The comparison length is $P=(2n-1)N(m)|C|$ for the ungrouped construction with the same code. These are formula evaluations for specific parameters. The large sequences are not enumerated and the parameters are not claimed optimal.

The binary necklace count is $N(d)=\frac{1}{d}\sum_{j=0}^{d-1}2^{\gcd(d,j)}$ by counting rotation-fixed words. Each rotation by $j$ has $\gcd(d,j)$ cycles with two choices per cycle. To count the VT classes, start with $a_0(0)=1$ and all other residues zero. Appending bit $0$ or $1$ at position $i$ gives
$$
a_i(s)=a_{i-1}(s)+a_{i-1}((s-i)\bmod (k+1)).
$$
The verifier checks $\sum_s a_i(s)=2^i$ at every step and uses $|C|=\min_s a_k(s)$. For example, $n=20$ gives $|C|=93$, $N(9)=60$, $N(10)=108$, $L=329220$ and $P=391716$.

The verifier checks $L<P$ on integers and compares these rows with its output. Each interval uses integer floor and ceiling at scale $10^4$.

| n | r | VT syndrome | $nL/2^n$ | $nP/2^n$ | $P/L$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 1 | 1 | [6.2793, 6.2794] | [7.4713, 7.4714] | [1.1898, 1.1899] |
| 30 | 2 | 0 | [5.3883, 5.3884] | [7.4002, 7.4003] | [1.3733, 1.3734] |
| 60 | 4 | 1 | [4.7415, 4.7416] | [7.6776, 7.6777] | [1.6192, 1.6193] |
| 100 | 5 | 1 | [4.4921, 4.4922] | [7.8039, 7.8040] | [1.7372, 1.7373] |
| 200 | 6 | 1 | [4.2786, 4.2787] | [7.9009, 7.9010] | [1.8465, 1.8466] |
| 500 | 7 | 1 | [4.1307, 4.1308] | [7.9601, 7.9602] | [1.9270, 1.9271] |
| 1000 | 8 | 1 | [4.0727, 4.0728] | [7.9800, 7.9801] | [1.9593, 1.9594] |
