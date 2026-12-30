import GroupedTransfer

open GroupedTransfer

namespace StatementChecks

-- Check the four indexing rules by definitional equality, including the final padding.
theorem digitQ_rule (q r d x : Nat) :
    digitQ q r d x = (x / q ^ (r - 1 - d)) % q := rfl

theorem wordPT_rule (q r n : Nat) (p : Nat → Nat) (τ j : Nat) :
    wordPT q r n p τ j = if j < n - r then p j else digitQ q r (j - (n - r)) τ := rfl

theorem groupedBlock_rule (q r n : Nat) (p : Nat → Nat) (j : Nat) :
    groupedBlock q r n p j =
      if j < q ^ r * n then wordPT q r n p (j / n) (j % n)
      else if j - q ^ r * n < n - r then p (j - q ^ r * n) else 0 := rfl

theorem concatBlocks_rule (L : Nat) (b : Nat → Nat → Nat) (j : Nat) :
    concatBlocks L b j = b (j / L) (j % L) := rfl

-- Each theorem must supply the entire reviewed proposition, including all hypotheses.
theorem digitQ_lt_type : ∀ {q r d x : Nat}, 0 < q → digitQ q r d x < q :=
  @digitQ_lt

theorem digitQ_eq_of_eq_mod_type : ∀ {q r d x y : Nat}, x % q ^ r = y % q ^ r → d < r →
    digitQ q r d x = digitQ q r d y :=
  @digitQ_eq_of_eq_mod

theorem digitQ_high_type : ∀ {q r s d y : Nat}, d < s → s < r →
    digitQ q s d (y / q ^ (r - s)) = digitQ q r d y :=
  @digitQ_high

theorem digitQ_low_type : ∀ {q r s d y : Nat}, 0 < q → d < r - s → s < r →
    digitQ q (r - s) d (y % q ^ (r - s)) = digitQ q r (s + d) y :=
  @digitQ_low

theorem shifted_perm_surj_type : ∀ (q r s : Nat), 2 ≤ q → 1 ≤ s → s < r → ∀ x, x < q ^ r →
    ∃ i, i < q ^ r ∧ i % q ^ (r - s) = x / q ^ s ∧
      ((i + 1) % q ^ r) / q ^ (r - s) = x % q ^ s :=
  @shifted_perm_surj

theorem shifted_perm_digits_type : ∀ (q r s : Nat), 2 ≤ q → 1 ≤ s → s < r → ∀ τ, τ < q ^ r →
    ∃ i, i < q ^ r ∧
      (∀ u, u < r - s → digitQ q r (s + u) i = digitQ q r (s + u) τ) ∧
      (∀ d, d < s → digitQ q r d ((i + 1) % q ^ r) = digitQ q r d τ) :=
  @shifted_perm_digits

theorem rot_word_in_groupedBlock_type : ∀ (q r n : Nat), 2 ≤ q → 1 ≤ r → r ≤ n → ∀ (p : Nat → Nat) τ, τ < q ^ r →
    ∀ t, t < n → ∃ a, a + n ≤ (q ^ r + 1) * n - 1 ∧
      ∀ u, u < n → groupedBlock q r n p (a + u) = wordPT q r n p τ ((t + u) % n) :=
  @rot_word_in_groupedBlock

theorem grouped_transfer_windows_type : ∀ (q r n G : Nat), 2 ≤ q → 1 ≤ r → r ≤ n → ∀ (p : Nat → Nat → Nat) g,
    g < G → ∀ τ, τ < q ^ r → ∀ t, t < n →
    let L := (q ^ r + 1) * n - 1
    ∃ a, a + n ≤ G * L ∧ ∀ u, u < n →
      concatBlocks L (fun j => groupedBlock q r n (p j)) (a + u) =
        wordPT q r n (p g) τ ((t + u) % n) :=
  @grouped_transfer_windows

end StatementChecks
