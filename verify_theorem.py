from itertools import product

# 1. Verify the bijection lemma for q = 2, 3, 4 and r = 1..8
for q in (2, 3, 4):
    for r in range(1, 9 if q == 2 else (6 if q == 3 else 5)):
        M = q ** r
        for s in range(1, r):
            low_mod = q ** (r - s)
            high_mod = q ** s
            seen = set()
            for i in range(M):
                j = (i + 1) % M
                low = i % low_mod          # last (r-s) base-q digits of i
                high = j // low_mod        # first s base-q digits of (i+1) mod q^r
                val = low * high_mod + high
                seen.add(val)
            assert len(seen) == M, f"FAIL q={q} r={r} s={s}: {len(seen)} != {M}"
        print(f"Bijection OK: q={q}, r={r} (M={M})")

# 2. Verify FULL rotation coverage of B_r(w, c) directly by string slicing!
def build_block(c, w, r, q=2):
    # c has length k, w has length m-r, k + (m-r) + r = n
    M = q ** r
    cw = c + w
    parts = []
    for i in range(M):
        tau = format(i, f'0{r}b')
        parts.append(cw + tau)
    # Append cw + pref_{r-1}('0'*r) so all n rotations of all M words appear inside the block
    parts.append(cw + ('0' * (r - 1)))
    return ''.join(parts)

def check_block_rotations(c, w, r):
    cw = c + w
    n = len(cw) + r
    M = 1 << r
    blk = build_block(c, w, r)
    assert len(blk) == M * n + (n - 1), f"len mismatch: {len(blk)} != {M*n + n - 1}"
    # Collect ALL length-n windows of blk (NON-CYCLIC! inside blk itself!)
    windows = {blk[pos:pos + n] for pos in range(len(blk) - n + 1)}
    # Verify EVERY rotation of EVERY word c + w + tau is in windows
    for i in range(M):
        tau = format(i, f'0{r}b')
        word = cw + tau
        for t in range(n):
            rot = word[t:] + word[:t]
            assert rot in windows, f"MISSING rot_{t}({word}) in blk for c={c}, w={w}, r={r}"
    return len(blk)

for (k, mw, r) in [(3, 2, 1), (3, 2, 2), (3, 2, 3), (4, 3, 2), (4, 3, 3), (4, 2, 4)]:
    c = '101'[:k].ljust(k, '0')
    w = '011'[:mw].ljust(mw, '1')
    blen = check_block_rotations(c, w, r)
    n = k + mw + r
    M = 1 << r
    print(f"Block ALL-ROTATIONS OK: k={k}, |w|={mw}, r={r}, n={n}, len={blen} = {M}*n + (n-1) (ratio={(M+1)/M:.4f})")

# 3. Verify FULL binary single-deletion covering sequence S for small n!
def min_rot(w):
    m = len(w)
    return min(w[i:] + w[:i] for i in range(m))

def is_lyndon(w):
    m = len(w)
    return all(w < w[i:] + w[:i] for i in range(1, m))

def chp_unavoidable(m):
    if m == 0:
        return [""]
    necks = sorted({min_rot(''.join(w)) for w in product('01', repeat=m)})
    U = []
    for w in necks:
        for d in range(1, m + 1):
            lam = w[:d]
            if not is_lyndon(lam):
                continue
            pos = 0
            a = 0
            while pos + d <= m and w[pos:pos + d] == lam:
                a += 1
                pos += d
            r_str = w[pos:]
            if a >= 1 and len(r_str) < d:
                U.append(r_str + lam * a)
                break
    return U

def smallest_vt(k):
    classes = [[] for _ in range(k + 1)]
    for bits in product('01', repeat=k):
        s = ''.join(bits)
        syn = sum((i + 1) * (s[i] == '1') for i in range(k)) % (k + 1)
        classes[syn].append(s)
    return min(classes, key=len)

def verify_full_cover(S, n):
    p = len(S)
    covered = set()
    for a in range(p):
        win = ''.join(S[(a + j) % p] for j in range(n))
        for d in range(n):
            y = win[:d] + win[d + 1:]
            covered.add(y)
    assert len(covered) == (1 << (n - 1)), f"COVER FAIL: {len(covered)} != {1<<(n-1)}"

for (n, m, r) in [(6, 3, 1), (6, 3, 2), (7, 3, 2), (8, 4, 2), (8, 4, 3), (9, 4, 3), (10, 5, 3), (10, 5, 4)]:
    k = n - m
    mw = m - r
    U = chp_unavoidable(mw)
    C = smallest_vt(k)
    S = ''.join(build_block(c, w, r) for w in U for c in C)
    verify_full_cover(S, n)
    ratio = n * len(S) / (2 ** n)
    old_len = (2 * n - 1) * len(chp_unavoidable(m)) * len(C)
    old_ratio = n * old_len / (2 ** n)
    print(f"FULL COVER OK: n={n:2d}, m={m}, r={r}, |S|={len(S):5d} (ratio={ratio:.3f}) vs PTV={old_len:5d} (ratio={old_ratio:.3f})")
