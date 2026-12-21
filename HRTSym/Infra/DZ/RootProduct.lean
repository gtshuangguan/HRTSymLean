module

public import Mathlib
public import HRTSym.Frozen.Defs.E

public section
noncomputable section
namespace HRTSym

lemma dz_e_nat_mul (x : ℝ) (n : ℕ) : e x ^ n = e ((n : ℝ) * x) := by
  unfold e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Polynomial factorization gives the benchmark product, with a primitive
root chosen directly from the coprime numerator. -/
theorem dz_root_product_range (x : ℝ) (p N : ℕ) (hN : 0 < N)
    (hp : p.Coprime N) :
    ∏ n ∈ Finset.range N, ‖e x - e ((n : ℝ) * p / N)‖ = ‖e ((N : ℝ) * x) - 1‖ := by
  have hζ : IsPrimitiveRoot (e ((p : ℝ) / N)) N := by
    convert Complex.isPrimitiveRoot_exp_of_coprime p N (by omega) hp using 1 <;>
      simp [e]
  have hpoly := X_pow_sub_C_eq_prod hζ hN (one_pow N : (1 : ℂ) ^ N = 1)
  have heval := congrArg (Polynomial.eval (e x)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod, mul_one] at heval
  have hpowers (n : ℕ) : e ((p : ℝ) / N) ^ n = e ((n : ℝ) * p / N) := by
    rw [dz_e_nat_mul]
    congr 1
    ring
  simp_rw [hpowers] at heval
  rw [← norm_prod, ← heval, dz_e_nat_mul]

/-- The index-zero root can instead be represented by the endpoint `N`. -/
theorem dz_root_product (x : ℝ) (p N : ℕ) (hN : 0 < N)
    (hp : p.Coprime N) :
    ∏ n ∈ Finset.Icc 1 N, ‖e x - e ((n : ℝ) * p / N)‖ = ‖e ((N : ℝ) * x) - 1‖ := by
  have he : e ((N : ℝ) * p / N) = 1 := by
    rw [mul_div_cancel_left₀ _ (show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne')]
    unfold e
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((p : ℝ) : ℂ) =
      (p : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I p
  rw [← dz_root_product_range x p N hN hp,
    Finset.prod_range_eq_mul_Ico _ hN, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_succ_top (by omega : 1 ≤ N)]
  simp only [Nat.cast_zero, zero_mul, zero_div, e, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at *
  rw [he, mul_comm]

end HRTSym
end
end
