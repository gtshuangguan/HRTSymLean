module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- A polynomial cutoff costs a constant after normalization by M.
The exponent is arbitrary, so this includes the corrected M^(15/2) range. -/
theorem dz_small_j_harmonic (M A : ℝ) (R : ℕ) (hM : 1 ≤ M)
    (hA : 0 ≤ A) (hR : (R : ℝ) ≤ M ^ A) :
    (∑ j ∈ Finset.Icc 1 R, (j : ℝ)⁻¹) / M ≤ 1 + A := by
  have hMp : 0 < M := by linarith
  by_cases hR0 : R = 0
  · subst R
    simp
    linarith
  have hRp : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
  have hl := Real.log_le_log hRp hR
  rw [Real.log_rpow hMp] at hl
  have hh := harmonic_le_one_add_log R
  have hh' : (∑ j ∈ Finset.Icc 1 R, (j : ℝ)⁻¹) ≤ 1 + Real.log R := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using hh
  apply (div_le_iff₀ hMp).2
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_self hMp.le) hA
  nlinarith

end HRTSym
end
end
