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

end HRTSym
end
end
