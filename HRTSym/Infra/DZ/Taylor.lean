module

public import Mathlib
public import HRTSym.Infra.DZ.Analytic

public section
noncomputable section
namespace HRTSym

lemma dz_phase_taylor_half (u : ℝ) (hu : |u| ≤ 1 / 2) :
    ‖e u - 1 - 2 * Real.pi * Complex.I * (u : ℂ)‖ ≤
      (2 * Real.pi * |u|) ^ 2 * Real.exp Real.pi := by
  let w : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
  have hn : ‖w‖ = 2 * Real.pi * |u| := by
    simp [w, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  have he : (∑ m ∈ Finset.range 2, w ^ m / (m.factorial : ℂ)) = 1 + w := by
    norm_num [Finset.sum_range_succ]
  rw [he, hn] at hh
  have hrem : e u - 1 - w = Complex.exp w - (1 + w) := by
    change Complex.exp w - 1 - w = _
    ring
  change ‖e u - 1 - w‖ ≤ _
  rw [hrem]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

/-- The reciprocal Taylor remainder used on page 154 is uniformly bounded
away from the only singularity in (-1/2,1/2). -/
theorem dz_reciprocal_taylor (y : ℝ) (hy : |y| < 1 / 2) (hy0 : y ≠ 0) :
    ‖(e y - 1)⁻¹ - (2 * Real.pi * Complex.I * (y : ℂ))⁻¹‖ ≤
      (Real.pi / 2) * Real.exp Real.pi := by
  let w : ℂ := 2 * Real.pi * Complex.I * (y : ℂ)
  have hn : ‖w‖ = 2 * Real.pi * |y| := by
    simp [w, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hyp : 0 < |y| := abs_pos.mpr hy0
  have hw : w ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    positivity
  have hr : round y = 0 := round_eq_zero_iff.mpr ⟨by
    linarith [(abs_lt.mp hy).1], (abs_lt.mp hy).2⟩
  have hl : 4 * |y| ≤ ‖e y - 1‖ := by
    have hh := dz_chord_lower y 0
    simpa [distInt, hr, e] using hh
  have he : e y - 1 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  have hid : (e y - 1)⁻¹ - w⁻¹ = -(e y - 1 - w) / ((e y - 1) * w) := by
    field_simp
    <;> ring
  change ‖(e y - 1)⁻¹ - w⁻¹‖ ≤ _
  rw [hid, norm_div, norm_neg, norm_mul, hn]
  have ht := dz_phase_taylor_half y hy.le
  have ht' : ‖e y - 1 - w‖ ≤ (2 * Real.pi * |y|) ^ 2 * Real.exp Real.pi := ht
  have hd : 0 < (4 * |y|) * (2 * Real.pi * |y|) := by positivity
  calc
    _ ≤ ((2 * Real.pi * |y|) ^ 2 * Real.exp Real.pi) /
        ((4 * |y|) * (2 * Real.pi * |y|)) :=
      div_le_div₀ (by positivity) ht' hd
        (mul_le_mul_of_nonneg_right hl (by positivity))
    _ = (Real.pi / 2) * Real.exp Real.pi := by
      field_simp
      <;> ring

/-- Quantitative per-factor reduction to the real reciprocal sum. -/
theorem dz_factor_taylor (h y : ℝ) (hh : |h| ≤ 1 / 2)
    (hy : |y| < 1 / 2) (hy0 : y ≠ 0) :
    ‖(1 - e h) / (e y - 1) + ((h / y : ℝ) : ℂ)‖ ≤
      ((2 * Real.pi * |h|) ^ 2 * Real.exp Real.pi) / (4 * |y|) +
        (2 * Real.pi * |h|) * ((Real.pi / 2) * Real.exp Real.pi) := by
  let w : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * (t : ℂ)
  have hn (t : ℝ) : ‖w t‖ = 2 * Real.pi * |t| := by
    simp [w, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hr : round y = 0 := round_eq_zero_iff.mpr ⟨by
    linarith [(abs_lt.mp hy).1], (abs_lt.mp hy).2⟩
  have hl : 4 * |y| ≤ ‖e y - 1‖ := by
    simpa [distInt, hr, e] using dz_chord_lower y 0
  have he : e y - 1 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hp := abs_pos.mpr hy0
    linarith
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid : (1 - e h) / (e y - 1) + ((h / y : ℝ) : ℂ) =
      -(e h - 1 - w h) / (e y - 1) -
        w h * ((e y - 1)⁻¹ - (w y)⁻¹) := by
    dsimp [w]
    rw [Complex.ofReal_div]
    field_simp
    <;> ring
  rw [hid]
  calc
    _ ≤ ‖-(e h - 1 - w h) / (e y - 1)‖ +
        ‖w h * ((e y - 1)⁻¹ - (w y)⁻¹)‖ := norm_sub_le _ _
    _ = ‖e h - 1 - w h‖ / ‖e y - 1‖ +
        (2 * Real.pi * |h|) * ‖(e y - 1)⁻¹ - (w y)⁻¹‖ := by
      rw [norm_div, norm_neg, norm_mul, hn]
    _ ≤ _ := add_le_add
      (div_le_div₀ (by positivity) (dz_phase_taylor_half h hh)
        (by exact mul_pos (by norm_num) (abs_pos.mpr hy0)) hl)
      (mul_le_mul_of_nonneg_left (dz_reciprocal_taylor y hy hy0) (by positivity))

end HRTSym
end
end
