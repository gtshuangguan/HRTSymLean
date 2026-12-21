module

public import Mathlib
public import HRTSym.Infra.DZ.Elementary

public section
noncomputable section
namespace HRTSym

lemma dz_chord_upper_linear (x y : ℝ) :
    ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  rw [dz_chord]
  have he (t : ℝ) : e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [he]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

/-- DZ (9) needs `z ≠ 0`: the displayed quotient is zero at zero in Lean.
The nonzero condition holds at its uses by the separation hypotheses. -/
lemma dz_ineq9 (z : ℝ) (hz : |z| < 1 / 10) (hz0 : z ≠ 0) :
    1 / 2 ≤ ‖e z - 1‖ / (2 * Real.pi * |z|) ∧
      ‖e z - 1‖ / (2 * Real.pi * |z|) < 2 := by
  have hp : 0 < 2 * Real.pi * |z| := by positivity
  have he : e z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  have hl : 4 * |z| ≤ ‖e z - 1‖ := by
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
    have ht : |2 * Real.pi * z / 2| ≤ Real.pi / 2 := by
      rw [show 2 * Real.pi * z / 2 = Real.pi * z by ring, abs_mul,
        abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hs := Real.mul_abs_le_abs_sin ht
    have heq : 2 / Real.pi * |2 * Real.pi * z / 2| = 2 * |z| := by
      rw [show 2 * Real.pi * z / 2 = Real.pi * z by ring, abs_mul,
        abs_of_pos Real.pi_pos]
      field_simp
    rw [heq] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hu := dz_chord_upper_linear z 0
  simp only [sub_zero, e, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hu
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith [Real.pi_lt_four, abs_pos.mpr hz0]
  · apply (div_lt_iff₀ hp).2
    have hu' : ‖e z - 1‖ ≤ 2 * Real.pi * |z| := by simpa [e] using hu
    linarith

/-- A quantitative second-order phase expansion for the Taylor reduction. -/
lemma dz_phase_taylor (u : ℝ) (hu : 2 * Real.pi * |u| ≤ 1) :
    ‖e u - 1 - 2 * Real.pi * Complex.I * (u : ℂ)‖ ≤
      (2 * Real.pi * |u|) ^ 2 := by
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)‖ =
      2 * Real.pi * |u| := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hw := Complex.norm_exp_sub_one_sub_id_le
    (x := 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) (by rw [hn]; exact hu)
  rw [hn] at hw
  exact hw

/-- The exact identity behind the comparison factors in (8). -/
lemma dz_ratio_identity (x a b : ℝ) (hb : e (x - b) ≠ 1) :
    (e x - e a) / (e x - e b) =
      1 + (1 - e (a - b)) / (e (x - b) - 1) := by
  have he : e b ≠ 0 := Complex.exp_ne_zero _
  rw [dz_e_sub] at hb
  have hx : e x - e b ≠ 0 := by
    intro hh
    apply hb
    rw [sub_eq_zero.mp hh, div_self he]
  rw [dz_e_sub, dz_e_sub]
  field_simp
  ring

/-- A comparison factor is small if the phase perturbation is small relative
to the distance of the reference point from the integer lattice. -/
lemma dz_ratio_error_bound (x a b : ℝ) (hd : 0 < distInt (x - b)) :
    ‖(1 - e (a - b)) / (e (x - b) - 1)‖ ≤
      (2 * Real.pi * |a - b|) / (4 * distInt (x - b)) := by
  have hl := dz_chord_lower (x - b) 0
  have hu := dz_chord_upper_linear (a - b) 0
  simp only [sub_zero, e, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hl hu
  rw [norm_div, norm_sub_rev]
  exact div_le_div₀ (by positivity) (by simpa [e] using hu)
    (by positivity) (by simpa [e] using hl)

/-- The quadratic error in replacing a small factor by its exponential. -/
lemma dz_log_error (z : ℂ) (hz : ‖z‖ ≤ 1 / 10) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (by linarith : ‖z‖ < 1)
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).2
    linarith
  have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)
  nlinarith

lemma dz_one_add_ne_zero (z : ℂ) (hz : ‖z‖ ≤ 1 / 10) : 1 + z ≠ 0 := by
  intro he
  have he' : z = -1 := by linear_combination he
  subst z
  norm_num at hz

/-- Explicit version of the elementary estimate immediately after DZ (9). -/
theorem dz_factor_exp (z : ℂ) (hz : ‖z‖ ≤ 1 / 10) :
    Real.exp (-‖z‖ ^ 2) ≤ ‖(1 + z) / Complex.exp z‖ ∧
    ‖(1 + z) / Complex.exp z‖ ≤ Real.exp (‖z‖ ^ 2) := by
  have heq : (1 + z) / Complex.exp z =
      Complex.exp (Complex.log (1 + z) - z) := by
    rw [Complex.exp_sub, Complex.exp_log (dz_one_add_ne_zero z hz)]
  rw [heq, Complex.norm_exp]
  have hb := (Complex.abs_re_le_norm (Complex.log (1 + z) - z)).trans
    (dz_log_error z hz)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hb).1,
    Real.exp_le_exp.mpr (abs_le.mp hb).2⟩

/-- Summing the quadratic errors gives the finite product comparison used on A. -/
theorem dz_product_exp {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1 / 10) :
    Real.exp (-∑ i ∈ s, ‖z i‖ ^ 2) * ‖Complex.exp (∑ i ∈ s, z i)‖ ≤
      ∏ i ∈ s, ‖1 + z i‖ ∧
    (∏ i ∈ s, ‖1 + z i‖) ≤
      Real.exp (∑ i ∈ s, ‖z i‖ ^ 2) * ‖Complex.exp (∑ i ∈ s, z i)‖ := by
  have he (i) : ‖1 + z i‖ = ‖(1 + z i) / Complex.exp (z i)‖ *
      ‖Complex.exp (z i)‖ := by
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
  have hp : (∏ i ∈ s, ‖1 + z i‖) =
      (∏ i ∈ s, ‖(1 + z i) / Complex.exp (z i)‖) *
      ‖Complex.exp (∑ i ∈ s, z i)‖ := by
    simp_rw [he]
    rw [Finset.prod_mul_distrib, Complex.exp_sum, norm_prod]
  rw [hp]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i hi => (dz_factor_exp (z i) (hz i hi)).1)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i hi => (dz_factor_exp (z i) (hz i hi)).2)

/-- The far factors only require a first-order summable error. -/
theorem dz_far_product {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1 / 2) :
    Real.exp (-(3 / 2) * ∑ i ∈ s, ‖z i‖) ≤ (∏ i ∈ s, ‖1 + z i‖) ∧
      (∏ i ∈ s, ‖1 + z i‖) ≤ Real.exp ((3 / 2) * ∑ i ∈ s, ‖z i‖) := by
  have hf (i) (hi : i ∈ s) :
      Real.exp (-(3 / 2) * ‖z i‖) ≤ ‖1 + z i‖ ∧
        ‖1 + z i‖ ≤ Real.exp ((3 / 2) * ‖z i‖) := by
    have hn : 1 + z i ≠ 0 := by
      intro he
      have he' : z i = -1 := by linear_combination he
      have h := hz i hi
      rw [he'] at h
      norm_num at h
    have hb := (Complex.abs_re_le_norm (Complex.log (1 + z i))).trans
      (Complex.norm_log_one_add_half_le_self (hz i hi))
    rw [← Complex.exp_log hn, Complex.norm_exp]
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1]),
      Real.exp_le_exp.mpr (abs_le.mp hb).2⟩
  constructor
  · rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i hi => (hf i hi).1)
  · rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i hi => (hf i hi).2)

end HRTSym
end
end
