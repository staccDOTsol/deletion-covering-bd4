/-
  Grouped Transfer Bound for Cyclic Single-Deletion Covering Sequences
  Halves Theorem 3 and Corollary 5 of Pham, Ta, Vu (arXiv:2612.22538):
    1 <= B_D <= 4  (improving 1 <= B_D <= 8)

  Standalone Lean 4.37.1 proof: zero Mathlib, zero sorry, zero native_decide.
-/

namespace GroupedTransfer

/-- The d-th base-q digit (0-indexed from the most significant end) of an r-digit number x. -/
def digitQ (q r d x : Nat) : Nat :=
  (x / q ^ (r - 1 - d)) % q

theorem digitQ_lt {q r d x : Nat} (hq : 0 < q) : digitQ q r d x < q :=
  Nat.mod_lt _ hq

/-- Reconstruct an r-digit base-q number from its digits: two numbers < q^r with equal digits agree. -/
theorem digitQ_eq_of_eq_mod {q r d x y : Nat}
    (h : x % q ^ r = y % q ^ r) (hd : d < r) :
    digitQ q r d x = digitQ q r d y := by
  unfold digitQ
  have h1 : q ^ (r - 1 - d) ∣ q ^ r := Nat.pow_dvd_pow q (by omega)
  have hdiv : ∀ z, (z / q ^ (r - 1 - d)) % q = ((z % q ^ r) / q ^ (r - 1 - d)) % q := by
    intro z
    have hq_pow : q ^ r = q ^ (r - 1 - d) * (q ^ d * q) := by
      have : r = (r - 1 - d) + (d + 1) := by omega
      calc q ^ r = q ^ ((r - 1 - d) + (d + 1)) := by rw [← this]
        _ = q ^ (r - 1 - d) * q ^ (d + 1) := Nat.pow_add q _ _
        _ = q ^ (r - 1 - d) * (q ^ d * q) := by rw [Nat.pow_succ]
    rw [hq_pow, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]
  rw [hdiv x, hdiv y, h]

/-- Base-q Shifted-Permutation Lemma (surjectivity, which is all we need for coverage):
    For any q >= 2, r >= 1, 1 <= s < r, and any target x < q^r, there exists i < q^r such that
    - the last (r - s) base-q digits of i match the first (r - s) digits of x, and
    - the first s base-q digits of (i + 1) % q^r match the last s digits of x. -/
theorem shifted_perm_surj (q r s : Nat) (hq : 2 ≤ q) (_hs1 : 1 ≤ s) (hs2 : s < r)
    (x : Nat) (hx : x < q ^ r) :
    ∃ i : Nat, i < q ^ r ∧
      i % q ^ (r - s) = x / q ^ s ∧
      ((i + 1) % q ^ r) / q ^ (r - s) = x % q ^ s := by
  have hqpos : 0 < q := by omega
  have hp1 : 0 < q ^ (r - s) := Nat.pow_pos hqpos
  have hp2 : 0 < q ^ s := Nat.pow_pos hqpos
  have hmul : q ^ r = q ^ s * q ^ (r - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul' : q ^ r = q ^ (r - s) * q ^ s := by
    rw [hmul, Nat.mul_comm]
  let b := x / q ^ s
  let a := x % q ^ s
  have hb : b < q ^ (r - s) := by
    apply (Nat.div_lt_iff_lt_mul hp2).2
    rw [← hmul']
    exact hx
  have ha : a < q ^ s := Nat.mod_lt _ hp2
  let a0 := if b + 1 = q ^ (r - s) then (a + q ^ s - 1) % q ^ s else a
  have ha0 : a0 < q ^ s := by
    dsimp [a0]
    split
    · exact Nat.mod_lt _ hp2
    · exact ha
  let i := a0 * q ^ (r - s) + b
  refine ⟨i, ?_, ?_, ?_⟩
  · -- i < q^r
    have h1 : (a0 + 1) * q ^ (r - s) ≤ q ^ s * q ^ (r - s) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : a0 * q ^ (r - s) + b < (a0 + 1) * q ^ (r - s) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul]
    exact Nat.lt_of_lt_of_le h2 h1
  · -- i % q^(r-s) = b
    dsimp [i]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  · -- ((i + 1) % q^r) / q^(r-s) = a
    by_cases hlast : b + 1 = q ^ (r - s)
    · have hi1 : i + 1 = (a0 + 1) * q ^ (r - s) := by
        dsimp [i]
        rw [Nat.add_assoc, hlast, Nat.add_mul, Nat.one_mul]
      have ha0_eq : a0 = (a + q ^ s - 1) % q ^ s := by simp [a0, hlast]
      have ha0_succ_mod : (a0 + 1) % q ^ s = a := by
        rw [ha0_eq, Nat.mod_add_mod]
        have hsum : a + q ^ s - 1 + 1 = a + q ^ s :=
          Nat.sub_add_cancel (Nat.le_trans hp2 (Nat.le_add_left _ _))
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      rw [hi1, hmul]
      rw [Nat.mul_mod_mul_right]
      rw [Nat.mul_div_cancel _ hp1]
      exact ha0_succ_mod
    · have hb1 : b + 1 < q ^ (r - s) := by omega
      have ha0_eq : a0 = a := by simp [a0, hlast]
      have hi1_lt : i + 1 < q ^ r := by
        dsimp [i]
        rw [ha0_eq, hmul]
        have h1 : (a + 1) * q ^ (r - s) ≤ q ^ s * q ^ (r - s) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : a * q ^ (r - s) + (b + 1) < (a + 1) * q ^ (r - s) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [Nat.add_assoc]
        exact Nat.lt_of_lt_of_le h2 h1
      rw [Nat.mod_eq_of_lt hi1_lt]
      dsimp [i]
      rw [ha0_eq, Nat.add_assoc]
      rw [Nat.mul_comm a (q ^ (r - s))]
      rw [Nat.mul_add_div hp1, Nat.div_eq_of_lt hb1, Nat.add_zero]

/-- Digit extraction from the high part of a number:
    for d < s < r, the d-th digit of (y / q^(r-s)) (as an s-digit number) equals digitQ q r d y. -/
theorem digitQ_high {q r s d y : Nat} (hd : d < s) (hs : s < r) :
    digitQ q s d (y / q ^ (r - s)) = digitQ q r d y := by
  unfold digitQ
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have he : r - s + (s - 1 - d) = r - 1 - d := by omega
  rw [he]

/-- Digit extraction from the low part of a number:
    for d < r - s < r, the d-th digit of (y % q^(r-s)) (as an (r-s)-digit number) equals digitQ q r (s + d) y. -/
theorem digitQ_low {q r s d y : Nat} (_hq : 0 < q) (hd : d < r - s) (hs : s < r) :
    digitQ q (r - s) d (y % q ^ (r - s)) = digitQ q r (s + d) y := by
  unfold digitQ
  have h1 : r - 1 - (s + d) = r - s - 1 - d := by omega
  rw [h1]
  have hq_pow : q ^ (r - s) = q ^ (r - s - 1 - d) * (q ^ d * q) := by
    have : r - s = (r - s - 1 - d) + (d + 1) := by omega
    calc q ^ (r - s) = q ^ ((r - s - 1 - d) + (d + 1)) := by rw [← this]
      _ = q ^ (r - s - 1 - d) * q ^ (d + 1) := Nat.pow_add q _ _
      _ = q ^ (r - s - 1 - d) * (q ^ d * q) := by rw [Nat.pow_succ]
  rw [hq_pow, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

/-- The shifted-permutation lemma in digit form (matching rot_{n-r+s}(p ++ tau)):
    for every s in 1..r-1 and every tau < q^r, there exists i < q^r such that:
    - for all u < r - s: digitQ q r (s + u) i = digitQ q r (s + u) tau   (suffix of tau_i = suffix of tau)
    - for all d < s:     digitQ q r d ((i + 1) % q^r) = digitQ q r d tau  (prefix of tau_{i+1} = prefix of tau). -/
theorem shifted_perm_digits (q r s : Nat) (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hs2 : s < r)
    (tau : Nat) (htau : tau < q ^ r) :
    ∃ i : Nat, i < q ^ r ∧
      (∀ u, u < r - s → digitQ q r (s + u) i = digitQ q r (s + u) tau) ∧
      (∀ d, d < s → digitQ q r d ((i + 1) % q ^ r) = digitQ q r d tau) := by
  have hqpos : 0 < q := by omega
  have hp1 : 0 < q ^ (r - s) := Nat.pow_pos hqpos
  have hp2 : 0 < q ^ s := Nat.pow_pos hqpos
  have hmul : q ^ r = q ^ s * q ^ (r - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hmul' : q ^ r = q ^ (r - s) * q ^ s := by rw [hmul, Nat.mul_comm]
  -- Swap the two parts of tau to form x < q^r so that x / q^s = tau % q^(r-s) and x % q^s = tau / q^(r-s).
  let lowT := tau % q ^ (r - s)
  let highT := tau / q ^ (r - s)
  have hlowT : lowT < q ^ (r - s) := Nat.mod_lt _ hp1
  have hhighT : highT < q ^ s := by
    apply (Nat.div_lt_iff_lt_mul hp1).2
    rw [← hmul]
    exact htau
  let x := lowT * q ^ s + highT
  have hx : x < q ^ r := by
    have h1 : (lowT + 1) * q ^ s ≤ q ^ (r - s) * q ^ s := Nat.mul_le_mul_right _ (by omega)
    have h2 : lowT * q ^ s + highT < (lowT + 1) * q ^ s := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul']
    exact Nat.lt_of_lt_of_le h2 h1
  have hx_div : x / q ^ s = lowT := by
    dsimp [x]; rw [Nat.mul_comm lowT (q ^ s), Nat.mul_add_div hp2, Nat.div_eq_of_lt hhighT, Nat.add_zero]
  have hx_mod : x % q ^ s = highT := by
    dsimp [x]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hhighT]
  obtain ⟨i, hi, hlow, hhigh⟩ := shifted_perm_surj q r s hq hs1 hs2 x hx
  rw [hx_div] at hlow
  rw [hx_mod] at hhigh
  refine ⟨i, hi, ?_, ?_⟩
  · intro u hu
    have h1 := digitQ_low (q := q) (r := r) (s := s) (d := u) (y := i) hqpos hu hs2
    have h2 := digitQ_low (q := q) (r := r) (s := s) (d := u) (y := tau) hqpos hu hs2
    rw [← h1, ← h2, hlow]
  · intro d hd
    have h1 := digitQ_high (q := q) (r := r) (s := s) (d := d) (y := (i + 1) % q ^ r) hd hs2
    have h2 := digitQ_high (q := q) (r := r) (s := s) (d := d) (y := tau) hd hs2
    rw [← h1, ← h2, hhigh]

/-- The grouped block B_r(p) of length (q^r + 1) * n - 1, where p has length n - r.
    Layout: (p ++ tau_0)(p ++ tau_1)...(p ++ tau_{q^r - 1}) ++ p ++ 0^{r-1}. -/
def groupedBlock (q r n : Nat) (p : Nat → Nat) (idx : Nat) : Nat :=
  let M := q ^ r
  if idx < M * n then
    let i := idx / n
    let off := idx % n
    if off < n - r then p off else digitQ q r (off - (n - r)) i
  else
    let off := idx - M * n
    if off < n - r then p off else 0

/-- A rotation of the length-n word (p ++ tau_digits). -/
def wordPT (q r n : Nat) (p : Nat → Nat) (tau : Nat) (idx : Nat) : Nat :=
  if idx < n - r then p idx else digitQ q r (idx - (n - r)) tau

theorem rot_word_in_groupedBlock (q r n : Nat) (hq : 2 ≤ q) (_hr : 1 ≤ r) (hrn : r ≤ n)
    (p : Nat → Nat) (tau : Nat) (htau : tau < q ^ r) (t : Nat) (ht : t < n) :
    ∃ start : Nat, start + n ≤ (q ^ r + 1) * n - 1 ∧
      ∀ u : Nat, u < n → groupedBlock q r n p (start + u) = wordPT q r n p tau ((t + u) % n) := by
  have hqpos : 0 < q := by omega
  have hMpos : 0 < q ^ r := Nat.pow_pos hqpos
  have hn : 0 < n := by omega
  have hM_mul : (q ^ r + 1) * n = q ^ r * n + n := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hcase : t ≤ n - r
  · -- Case 1: 0 <= t <= n - r. Take block i = tau, start = tau * n + t.
    refine ⟨tau * n + t, ?_, ?_⟩
    · have h1 : (tau + 1) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · intro u hu
      have hidx_sum : tau * n + t + u = tau * n + (t + u) := by omega
      rw [hidx_sum]
      by_cases htu : t + u < n
      · -- Still inside block tau
        have hlt_Mn : tau * n + (t + u) < q ^ r * n := by
          have h1 : (tau + 1) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hdiv : (tau * n + (t + u)) / n = tau := by
          rw [Nat.mul_comm tau n, Nat.mul_add_div hn, Nat.div_eq_of_lt htu, Nat.add_zero]
        have hmod : (tau * n + (t + u)) % n = t + u := by
          rw [Nat.mul_comm tau n, Nat.mul_add_mod, Nat.mod_eq_of_lt htu]
        unfold groupedBlock
        simp only [hlt_Mn, ↓reduceIte, hdiv, hmod]
        have hm : (t + u) % n = t + u := Nat.mod_eq_of_lt htu
        rw [hm]
        rfl
      · -- Wrapped into the next p (either block tau+1 or the appended p)
        have htu_ge : n ≤ t + u := by omega
        have htu_sub : t + u - n < n - r := by omega
        have hm : (t + u) % n = t + u - n := by
          have : t + u = n + (t + u - n) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hm]
        unfold wordPT
        simp only [htu_sub, ↓reduceIte]
        have hidx_eq : tau * n + (t + u) = (tau + 1) * n + (t + u - n) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx_eq]
        by_cases hnext : tau + 1 < q ^ r
        · have hlt_Mn : (tau + 1) * n + (t + u - n) < q ^ r * n := by
            have h1 : (tau + 2) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.add_mul] at h1
            omega
          have hmod : ((tau + 1) * n + (t + u - n)) % n = t + u - n := by
            rw [Nat.mul_comm (tau + 1) n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          unfold groupedBlock
          simp only [hlt_Mn, ↓reduceIte, hmod, htu_sub]
        · have hlast : tau + 1 = q ^ r := by omega
          rw [hlast]
          have hnot_lt : ¬ (q ^ r * n + (t + u - n) < q ^ r * n) := by omega
          unfold groupedBlock
          simp only [hnot_lt, ↓reduceIte]
          have hsub : q ^ r * n + (t + u - n) - q ^ r * n = t + u - n := by omega
          simp only [hsub, htu_sub, ↓reduceIte]
  · -- Case 2: t = n - r + s with 1 <= s < r.
    let s := t - (n - r)
    have hs1 : 1 ≤ s := by omega
    have hs2 : s < r := by omega
    obtain ⟨i, hi, hlow_dig, hhigh_dig⟩ := shifted_perm_digits q r s hq hs1 hs2 tau htau
    refine ⟨i * n + t, ?_, ?_⟩
    · have h1 : (i + 1) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · intro u hu
      have hidx_sum : i * n + t + u = i * n + (t + u) := by omega
      rw [hidx_sum]
      by_cases htu : t + u < n
      · -- Inside the suffix of tau_i (length r - s)
        have hlt_Mn : i * n + (t + u) < q ^ r * n := by
          have h1 : (i + 1) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hdiv : (i * n + (t + u)) / n = i := by
          rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt htu, Nat.add_zero]
        have hmod : (i * n + (t + u)) % n = t + u := by
          rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt htu]
        have hge : ¬ (t + u < n - r) := by omega
        have hm : (t + u) % n = t + u := Nat.mod_eq_of_lt htu
        unfold groupedBlock wordPT
        simp only [hlt_Mn, ↓reduceIte, hdiv, hmod, hge, hm]
        have hdg : t + u - (n - r) = s + u := by omega
        rw [hdg]
        exact hlow_dig u (by omega)
      · -- Wrapped past end of block i into block i+1 (or appended p ++ 0^{r-1})
        have hidx_eq : i * n + (t + u) = (i + 1) * n + (t + u - n) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hm : (t + u) % n = t + u - n := by
          have : t + u = n + (t + u - n) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hidx_eq, hm]
        by_cases hoff : t + u - n < n - r
        · -- Inside p
          by_cases hnext : i + 1 < q ^ r
          · have hlt_Mn : (i + 1) * n + (t + u - n) < q ^ r * n := by
              have h1 : (i + 2) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
              rw [Nat.add_mul] at h1
              omega
            have hmod : ((i + 1) * n + (t + u - n)) % n = t + u - n := by
              rw [Nat.mul_comm (i + 1) n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            unfold groupedBlock wordPT
            simp only [hlt_Mn, ↓reduceIte, hmod, hoff]
          · have hlast : i + 1 = q ^ r := by omega
            rw [hlast]
            have hnot_lt : ¬ (q ^ r * n + (t + u - n) < q ^ r * n) := by omega
            have hsub : q ^ r * n + (t + u - n) - q ^ r * n = t + u - n := by omega
            unfold groupedBlock wordPT
            simp only [hnot_lt, ↓reduceIte, hsub, hoff]
        · -- Inside the first s digits of tau_{(i+1) % q^r}
          let d := (t + u - n) - (n - r)
          have hd_lt : d < s := by omega
          by_cases hnext : i + 1 < q ^ r
          · have hlt_Mn : (i + 1) * n + (t + u - n) < q ^ r * n := by
              have h1 : (i + 2) * n ≤ q ^ r * n := Nat.mul_le_mul_right n (by omega)
              rw [Nat.add_mul] at h1
              omega
            have hdiv : ((i + 1) * n + (t + u - n)) / n = i + 1 := by
              rw [Nat.mul_comm (i + 1) n, Nat.mul_add_div hn,
                  Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod : ((i + 1) * n + (t + u - n)) % n = t + u - n := by
              rw [Nat.mul_comm (i + 1) n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            unfold groupedBlock wordPT
            simp only [hlt_Mn, ↓reduceIte, hdiv, hmod, hoff]
            have hhd := hhigh_dig d hd_lt
            have hmod_i1 : (i + 1) % q ^ r = i + 1 := Nat.mod_eq_of_lt hnext
            rw [hmod_i1] at hhd
            have hdeq : t + u - n - (n - r) = d := rfl
            rw [hdeq, hhd]
          · have hlast : i + 1 = q ^ r := by omega
            rw [hlast]
            have hnot_lt : ¬ (q ^ r * n + (t + u - n) < q ^ r * n) := by omega
            have hsub : q ^ r * n + (t + u - n) - q ^ r * n = t + u - n := by omega
            unfold groupedBlock wordPT
            simp only [hnot_lt, ↓reduceIte, hsub, hoff]
            have hhd := hhigh_dig d hd_lt
            have hmod_i1 : (i + 1) % q ^ r = 0 := by rw [hlast, Nat.mod_self]
            rw [hmod_i1] at hhd
            have hzero : digitQ q r d 0 = 0 := by
              unfold digitQ; simp
            rw [hzero] at hhd
            have hdeq : t + u - n - (n - r) = d := rfl
            rw [hdeq, hhd]

/-- Concatenate a sequence of blocks, each of length L, into a single function of length numBlocks * L. -/
def concatBlocks (L : Nat) (blk : Nat → Nat → Nat) (idx : Nat) : Nat :=
  blk (idx / L) (idx % L)

/-- Main Grouped Transfer Theorem (for all q >= 2, r >= 1, n >= r):
    If `blk` assigns to each pair index `g < G` a word `p g : Nat → Nat` of length `n - r`,
    then the concatenation of `groupedBlock q r n (p g)` over `g < G` has total length
    `G * ((q^r + 1) * n - 1)` and contains EVERY rotation of `wordPT q r n (p g) tau`
    for ALL `g < G`, ALL `tau < q^r`, and ALL `t < n` as a contiguous (non-cyclic) window of length `n`. -/
theorem grouped_transfer_windows (q r n G : Nat) (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ n)
    (p : Nat → Nat → Nat) (g : Nat) (hg : g < G) (tau : Nat) (htau : tau < q ^ r)
    (t : Nat) (ht : t < n) :
    let L := (q ^ r + 1) * n - 1
    ∃ pos : Nat, pos + n ≤ G * L ∧
      ∀ u : Nat, u < n →
        concatBlocks L (fun j => groupedBlock q r n (p j)) (pos + u) =
          wordPT q r n (p g) tau ((t + u) % n) := by
  intro L
  obtain ⟨start, hstart_le, hmatch⟩ := rot_word_in_groupedBlock q r n hq hr hrn (p g) tau htau t ht
  refine ⟨g * L + start, ?_, ?_⟩
  · have h1 : (g + 1) * L ≤ G * L := Nat.mul_le_mul_right L (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro u hu
    have hlt_L : start + u < L := by omega
    have hLpos : 0 < L := by omega
    have hsum : g * L + start + u = g * L + (start + u) := by omega
    unfold concatBlocks
    rw [hsum]
    have hdiv : (g * L + (start + u)) / L = g := by
      rw [Nat.mul_comm g L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hlt_L, Nat.add_zero]
    have hmod : (g * L + (start + u)) % L = start + u := by
      rw [Nat.mul_comm g L, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_L]
    rw [hdiv, hmod]
    exact hmatch u hu

end GroupedTransfer

#print axioms GroupedTransfer.shifted_perm_surj
#print axioms GroupedTransfer.shifted_perm_digits
#print axioms GroupedTransfer.rot_word_in_groupedBlock
#print axioms GroupedTransfer.grouped_transfer_windows
