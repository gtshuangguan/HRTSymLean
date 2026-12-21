module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.TfShiftBasic

public section
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
namespace HRTSym

theorem s3_tfShift_comm (z w : (ℝ × ℝ)) (f : L2R) :
    tfShift w (tfShift z f) =
      Complex.exp (2 * Real.pi * Complex.I * ((z.1*w.2-z.2*w.1 : ℝ) : ℂ)) • tfShift z (tfShift w f) := by
  set a := z.1
  set b := z.2
  set a' := w.1
  set b' := w.2
  have hzf := tfShift_apply_ae z f
  have hwf := tfShift_apply_ae w f
  have hzf' := (measurePreserving_sub_right volume a').quasiMeasurePreserving.ae_eq_comp hzf
  have hwf' := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hwf
  apply Lp.ext
  filter_upwards [tfShift_apply_ae w (tfShift z f),
    tfShift_apply_ae z (tfShift w f), Lp.coeFn_smul
      (Complex.exp (2 * Real.pi * Complex.I * ((z.1*w.2-z.2*w.1 : ℝ) : ℂ))) (tfShift z (tfShift w f)),
    hzf', hwf'] with t h1 h2 h3 h4 h5
  rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul]
  simp only [Function.comp_apply] at h4 h5
  rw [h4, h5, show t - a - a' = t - a' - a by abel]
  unfold e
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring


-- Adapted from HRTLean Infra/StftDecay.lean
@[expose] def s3_stft (g f : L2R) (z : ℝ × ℝ) : ℂ := inner ℂ (tfShift z g) f
/-- `V_g f(z) = conj(e^{2πi σ(z,w)}) V_{π(w)g} π(w)f (z)`. -/
theorem s3_stft_eq_conj_mul_stft (g f : L2R) (z w : (ℝ × ℝ)) :
    s3_stft g f z = starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((z.1*w.2-z.2*w.1 : ℝ) : ℂ))) *
      s3_stft (tfShift w g) (tfShift w f) z := by
  unfold s3_stft
  conv_lhs => rw [← (tfShift w).inner_map_map (tfShift z g) f]
  rw [s3_tfShift_comm, inner_smul_left]

/-- `|V_g f(w)| ≤ ‖g‖ ‖f‖`. -/
theorem s3_norm_stft_le (g f : L2R) (w : (ℝ × ℝ)) : ‖s3_stft g f w‖ ≤ ‖g‖ * ‖f‖ := by
  unfold s3_stft
  calc ‖inner ℂ (tfShift w g) f‖ ≤ ‖tfShift w g‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖g‖ * ‖f‖ := by rw [LinearIsometry.norm_map]


theorem s3_norm_sq_le (z : ℝ × ℝ) : ‖z‖^2 ≤ z.1^2+z.2^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg z.1]
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg z.2]

theorem s3_tendsto_stft_cocompact (g f : L2R) :
    Tendsto (s3_stft g f) (cocompact ((ℝ × ℝ))) (𝓝 0) := by
  set W : (ℝ × ℝ) → (ℝ × ℝ) := fun z => ((2 * (z.1^2+z.2^2))⁻¹ : ℝ) • (-z.2, z.1) with hWdef
  have hn : Tendsto (fun z : (ℝ × ℝ) => ‖z‖) (cocompact ((ℝ × ℝ))) atTop :=
    tendsto_norm_cocompact_atTop
  have hW : Tendsto W (cocompact ((ℝ × ℝ))) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun z : (ℝ × ℝ) => (2 * ‖z‖)⁻¹) (cocompact ((ℝ × ℝ))) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hn.const_mul_atTop two_pos)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hn.eventually_gt_atTop 0] with z hz
    have hs : 0 < z.1^2+z.2^2 := lt_of_lt_of_le (sq_pos_of_pos hz) (s3_norm_sq_le z)
    have hj : ‖(-z.2, z.1)‖ = ‖z‖ := by simp [Prod.norm_def, max_comm]
    rw [hWdef, norm_smul, hj, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_mul_eq_div, ← one_div (2 * ‖z‖)]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(z.1^2+z.2^2)) (by positivity : 0 < 2*‖z‖)).2
    nlinarith [s3_norm_sq_le z]
  have hbound : ∀ z : (ℝ × ℝ), z ≠ 0 → ‖s3_stft g f z‖ ≤
      (‖g - tfShift (W z) g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift (W z) f‖) / 2 := by
    intro z hz
    set w := W z
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hs : z.1^2+z.2^2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz') (s3_norm_sq_le z))
    have hsw : z.1*w.2-z.2*w.1 = 1 / 2 := by
      dsimp [w, W]
      field_simp [hs]
      ring
    have hneg : s3_stft g f z = -s3_stft (tfShift w g) (tfShift w f) z := by
      rw [s3_stft_eq_conj_mul_stft g f z w, hsw]
      have : Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 : ℝ)) : ℂ)) = -1 := by
        rw [show (2 * Real.pi * Complex.I * (((1 / 2 : ℝ)) : ℂ)) = Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [this]
      simp
    have h2 : (2 : ℂ) * s3_stft g f z =
        inner ℂ (tfShift z (g - tfShift w g)) f +
          inner ℂ (tfShift z (tfShift w g)) (f - tfShift w f) := by
      have := hneg
      unfold s3_stft at this ⊢
      rw [map_sub, inner_sub_left, inner_sub_right]
      linear_combination this
    have h3 : ‖(2 : ℂ) * s3_stft g f z‖ ≤ ‖g - tfShift w g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift w f‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc _ ≤ ‖tfShift z (g - tfShift w g)‖ * ‖f‖ := norm_inner_le_norm _ _
          _ = _ := by rw [LinearIsometry.norm_map]
      · calc _ ≤ ‖tfShift z (tfShift w g)‖ * ‖f - tfShift w f‖ := norm_inner_le_norm _ _
          _ = _ := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    rw [norm_mul, Complex.norm_two] at h3
    linarith
  have hconv : ∀ h : L2R, Tendsto (fun z => ‖h - tfShift (W z) h‖) (cocompact ((ℝ × ℝ))) (𝓝 0) := by
    intro h
    have := ((continuous_tfShift_apply h).tendsto 0).comp hW
    rw [show tfShift (0 : ℝ × ℝ) h = h from tfShift_zero h] at this
    simpa using (this.const_sub h).norm
  have hlim : Tendsto (fun z => (‖g - tfShift (W z) g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift (W z) f‖) / 2)
      (cocompact ((ℝ × ℝ))) (𝓝 0) := by
    simpa using (((hconv g).mul_const ‖f‖).add ((hconv f).const_mul ‖g‖)).div_const 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hn.eventually_gt_atTop 0] with z hz
  exact hbound z (norm_pos_iff.1 hz)


end HRTSym
end
end
