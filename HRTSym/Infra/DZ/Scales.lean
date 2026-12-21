module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- A finite sequence crossing a threshold has a first upward crossing. -/
lemma dz_scale_crossing (q : ℕ → ℝ) (L : ℕ) (T : ℝ)
    (h0 : q 0 ≤ T) (hL : T < q L) :
    ∃ j < L, q j ≤ T ∧ T < q (j + 1) := by
  induction L with
  | zero => exact (not_lt_of_ge h0 hL).elim
  | succ L ih =>
    by_cases hh : T < q L
    · obtain ⟨j, hj, hqj, hqj1⟩ := ih hh
      exact ⟨j, by omega, hqj, hqj1⟩
    · exact ⟨L, by omega, le_of_not_gt hh, hL⟩

lemma dz_scale_crossing_le (q : ℕ → ℝ) (L : ℕ) (T : ℝ)
    (h0 : q 0 < T) (hL : T ≤ q L) :
    ∃ j < L, q j < T ∧ T ≤ q (j + 1) := by
  induction L with
  | zero => exact (not_le_of_gt h0 hL).elim
  | succ L ih =>
    by_cases hh : T ≤ q L
    · obtain ⟨j, hj, hqj, hqj1⟩ := ih hh
      exact ⟨j, by omega, hqj, hqj1⟩
    · exact ⟨L, by omega, lt_of_not_ge hh, hL⟩

/-- A scale below a target, with the base scale admitted as a valid choice. -/
theorem dz_choose_l0 (q : ℕ → ℝ) (L : ℕ) (T C M : ℝ)
    (hCM : 0 < C * M) (h0 : q 0 < T) (hL : T ≤ q L)
    (hgrowth : ∀ i < L, q (i + 1) ≤ C * M * q i) :
    ∃ j < L, q j < T ∧ T / (C * M) ≤ q j ∧ T ≤ q (j + 1) := by
  obtain ⟨j, hj, hlow, hhigh⟩ := dz_scale_crossing_le q L T h0 hL
  refine ⟨j, hj, hlow, ?_, hhigh⟩
  apply (div_le_iff₀ hCM).2
  calc
    T ≤ q (j + 1) := hhigh
    _ ≤ C * M * q j := hgrowth j hj
    _ = q j * (C * M) := by ring

/-- Corrected l1 dichotomy. If the first crossing of M^4 occurs at l0,
the entire range is polynomially bounded and belongs to the trivial case. -/
theorem dz_choose_l1 (q : ℕ → ℝ) (L : ℕ) (M C : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C) (h0 : q 0 ≤ M ^ 4)
    (hgrowth : ∀ i < L, q (i + 1) ≤ C * M * q i) :
    q L ≤ C * M ^ 5 ∨
      ∃ l, 0 < l ∧ l < L ∧ M ^ 4 < q l ∧ q l ≤ C * M ^ 5 := by
  by_cases hh : q L ≤ C * M ^ 5
  · exact Or.inl hh
  · right
    have hM0 : 0 ≤ M := by linarith
    have hCM : 1 ≤ C * M := one_le_mul_of_one_le_of_one_le hC hM
    have hpow : M ^ 4 ≤ C * M ^ 5 := by
      have ht := mul_le_mul_of_nonneg_right hCM (pow_nonneg hM0 4)
      nlinarith [show C * M * M ^ 4 = C * M ^ 5 by ring]
    have hL : M ^ 4 < q L := hpow.trans_lt (lt_of_not_ge hh)
    obtain ⟨j, hj, hlow, hhigh⟩ := dz_scale_crossing q L (M ^ 4) h0 hL
    have hu : q (j + 1) ≤ C * M ^ 5 := by
      calc
        _ ≤ C * M * q j := hgrowth j hj
        _ ≤ C * M * M ^ 4 := mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = _ := by ring
    refine ⟨j + 1, by omega, ?_, hhigh, hu⟩
    by_contra hn
    have he : j + 1 = L := by omega
    rw [he] at hu
    exact hh hu

end HRTSym
end
end
