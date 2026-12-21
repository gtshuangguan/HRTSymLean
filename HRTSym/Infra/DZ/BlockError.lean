module

public import Mathlib
public import HRTSym.Infra.DZ.FracStability

public section
noncomputable section
namespace HRTSym

/-- Quantitative block replacement: count exceptional points and use
fractional-part stability everywhere else. -/
theorem dz_block_error_count (s : Finset ℤ) (x h : ℤ → ℝ) (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 0 < L)
    (hs : ∀ j ∈ s, L ≤ |(j : ℝ)|)
    (hh : ∀ j ∈ s, |h j| ≤ ε) :
    |∑ j ∈ s, (Int.fract (x j + h j) - Int.fract (x j)) / j| ≤
      (ε * s.card + (s.filter (fun j => distInt (x j) ≤ ε)).card) / L := by
  classical
  have hw (j) (hj : j ∈ s) : |(j : ℝ)⁻¹| ≤ L⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hL (hs j hj)
  calc
    _ = |∑ j ∈ s, (j : ℝ)⁻¹ *
        (Int.fract (x j + h j) - Int.fract (x j))| := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ ∑ j ∈ s, |(j : ℝ)⁻¹| *
        (if ε < distInt (x j) then ε else 1) :=
      dz_fract_block_error s x h (fun j => (j : ℝ)⁻¹) ε hh
    _ ≤ ∑ j ∈ s, L⁻¹ * (ε + if distInt (x j) ≤ ε then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : ε < distInt (x j)
      · simp only [he, ite_true, not_le.mpr he, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_right (hw j hj) hε
      · have he' : distInt (x j) ≤ ε := le_of_not_gt he
        simp only [he, ite_false, he', ite_true, mul_one]
        calc
          _ ≤ L⁻¹ := hw j hj
          _ ≤ L⁻¹ * (ε + 1) := by nlinarith [inv_pos.mpr hL]
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_boole]
      ring

end HRTSym
end
end
