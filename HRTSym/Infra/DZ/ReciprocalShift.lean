module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- Replacing j-theta by j costs a summable square error. -/
theorem dz_reciprocal_shift (j θ : ℝ) (hj : 1 ≤ |j|) (hθ : |θ| ≤ 1 / 2) :
    |(j - θ)⁻¹ - j⁻¹| ≤ 1 / j ^ 2 := by
  have hjp : 0 < |j| := by linarith
  have hlow : |j| / 2 ≤ |j - θ| := by
    have htri : |j| ≤ |j - θ| + |θ| := by
      simpa using (abs_add_le (j - θ) θ)
    linarith
  have hdiff : 0 < |j - θ| := lt_of_lt_of_le (half_pos hjp) hlow
  have hj0 : j ≠ 0 := abs_pos.mp hjp
  have hd0 : j - θ ≠ 0 := abs_pos.mp hdiff
  have he : (j - θ)⁻¹ - j⁻¹ = θ / ((j - θ) * j) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul]
  calc
    _ ≤ (1 / 2) / ((|j| / 2) * |j|) :=
      div_le_div₀ (by norm_num) hθ (by positivity)
        (mul_le_mul_of_nonneg_right hlow (abs_nonneg j))
    _ = 1 / j ^ 2 := by rw [← sq_abs j]; field_simp

/-- Uniform finite-set form, ready for the near-range reindexing. -/
theorem dz_reciprocal_shift_sum (s : Finset ℤ) (θ : ℝ)
    (hθ : |θ| ≤ 1 / 2) (hs : ∀ j ∈ s, j ≠ 0) :
    |∑ j ∈ s, (((j : ℝ) - θ)⁻¹ - (j : ℝ)⁻¹)| ≤
      ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ j ∈ s, |((j : ℝ) - θ)⁻¹ - (j : ℝ)⁻¹| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, 1 / (j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply dz_reciprocal_shift _ θ _ hθ
      have : (1 : ℤ) ≤ |j| := Int.one_le_abs (hs j hj)
      exact_mod_cast this
    _ ≤ _ := by
      apply Summable.sum_le_tsum
      · intro j hj
        positivity
      · exact (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))

end HRTSym
end
end
