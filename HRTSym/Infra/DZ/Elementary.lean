module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt

public section
noncomputable section
namespace HRTSym

lemma dz_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma dz_e_sub (x y : ℝ) : e (x - y) = e x / e y := by
  unfold e
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub]

lemma dz_e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma dz_e_sub_int (x : ℝ) (m : ℤ) : e (x - m) = e x := by
  rw [dz_e_sub, dz_e_int, div_one]

lemma dz_chord (x y : ℝ) : ‖e x - e y‖ = ‖e (x - y) - 1‖ := by
  rw [dz_e_sub, div_sub_one (show e y ≠ 0 from Complex.exp_ne_zero _), norm_div, dz_norm_e, div_one]

lemma dz_chord_lower (x y : ℝ) : 4 * distInt (x - y) ≤ ‖e x - e y‖ := by
  rw [dz_chord, ← dz_e_sub_int (x - y) (round (x - y))]
  set t := x - y - (round (x - y) : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round (x - y)
  have hexp : e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hbound : |2 * Real.pi * t / 2| ≤ Real.pi / 2 := by
    rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul,
      abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hbound
  have hp : 2 / Real.pi * |2 * Real.pi * t / 2| = 2 * |t| := by
    rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul,
      abs_of_pos Real.pi_pos]
    field_simp
  rw [hp] at hs
  change 4 * |t| ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma dz_chord_upper (x y : ℝ) : ‖e x - e y‖ ≤ 2 := by
  calc
    ‖e x - e y‖ ≤ ‖e x‖ + ‖e y‖ := norm_sub_le _ _
    _ = 2 := by rw [dz_norm_e, dz_norm_e]; norm_num

/-- Uniform bounds when the number of factors is bounded. In particular this
handles the source's exceptional regime `100 < N < 200` without selecting
200 distinct indices. No continued-fraction assumptions are required. -/
theorem dz_bounded_product (α δ x : ℝ) (B N : ℕ) (hδ : 0 < δ)
    (hδB : 4 * δ / (B : ℝ) ≤ 1) (hN : 0 < N) (hNB : N ≤ B)
    (hsep : ∀ n ∈ Finset.Icc 1 N, δ / (N : ℝ) ≤ distInt (x - (n : ℝ) * α)) :
    (4 * δ / (B : ℝ)) ^ B ≤ ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ∧
    ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ≤ (2 : ℝ) ^ B := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast hN.trans_le hNB
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 ≤ 4 * δ / (B : ℝ) := by positivity
  have hcard : (Finset.Icc 1 N).card = N := by simp
  constructor
  · calc
      (4 * δ / (B : ℝ)) ^ B ≤ (4 * δ / (B : ℝ)) ^ N :=
        pow_le_pow_of_le_one ha hδB hNB
      _ = ∏ _n ∈ Finset.Icc 1 N, (4 * δ / (B : ℝ)) := by rw [Finset.prod_const, hcard]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ha) (by
        intro n hn
        have hs := hsep n hn
        have hc := dz_chord_lower x (α * (n : ℝ))
        rw [mul_comm (n : ℝ) α] at hs
        have hd : δ / (B : ℝ) ≤ δ / (N : ℝ) :=
          div_le_div_of_nonneg_left hδ.le hNr (by exact_mod_cast hNB)
        calc
          4 * δ / (B : ℝ) = 4 * (δ / (B : ℝ)) := by ring
          _ ≤ 4 * distInt (x - α * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hd.trans hs) (by norm_num)
          _ ≤ _ := hc)
  · calc
      _ ≤ ∏ _n ∈ Finset.Icc 1 N, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => dz_chord_upper _ _)
      _ = (2 : ℝ) ^ N := by simp [hcard]
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hNB

/-- Explicit constants for the bounded-denominator regime. -/
theorem dz_small_N (α δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (N : ℕ), 0 < N → N ≤ 200 → ∀ x : ℝ,
        (∀ n ∈ Finset.Icc 1 N,
          δ / (N : ℝ) ≤ distInt (x - (n : ℝ) * α)) →
        c₂ ≤ ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ∧
        ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ≤ c₁ := by
  refine ⟨2 ^ 200, (4 * δ / 200) ^ 200, by positivity, by positivity, ?_⟩
  intro N hN hNB x hx
  apply dz_bounded_product α δ x 200 N hδ0 _ hN hNB hx
  norm_num
  linarith

/-- Equation (6), separated from continued-fraction construction. -/
lemma dz_ineq6 (α p : ℝ) (N Q n : ℕ) (hN : 0 < N) (hNQ : N ≤ Q)
    (hn : n ≤ N) (happrox : |α - p / N| ≤ 1 / ((N : ℝ) * Q)) :
    |(n : ℝ) * α - (n : ℝ) * p / N| ≤ 1 / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hN.trans_le hNQ
  calc
    |(n : ℝ) * α - (n : ℝ) * p / N| = (n : ℝ) * |α - p / N| := by
      rw [show (n : ℝ) * α - (n : ℝ) * p / N =
        (n : ℝ) * (α - p / N) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ (N : ℝ) * (1 / ((N : ℝ) * Q)) :=
      mul_le_mul (by exact_mod_cast hn) happrox (abs_nonneg _) hNr.le
    _ = 1 / (Q : ℝ) := by field_simp
    _ ≤ 1 / (N : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hNr (by exact_mod_cast hNQ)

end HRTSym
end
end
