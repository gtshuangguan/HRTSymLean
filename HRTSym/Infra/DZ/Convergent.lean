module

public import Mathlib
public import HRTSym.Infra.DZ.RootProduct

public section
noncomputable section
namespace HRTSym

lemma dz_convergent_nonneg (α : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ α.convergent k := by
  induction k generalizing α with
  | zero =>
    rw [Real.convergent_zero]
    exact_mod_cast Int.floor_nonneg.mpr hα
  | succ k ih =>
    rw [Real.convergent_succ]
    have hf : (0 : ℚ) ≤ (⌊α⌋ : ℤ) := by exact_mod_cast Int.floor_nonneg.mpr hα
    exact add_nonneg hf (inv_nonneg.mpr (ih _ (inv_nonneg.mpr (Int.fract_nonneg α))))

lemma dz_convergent_num_nonneg (α : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ (α.convergent k).num :=
  Rat.num_nonneg.mpr (dz_convergent_nonneg α hα k)

lemma dz_convergent_ge_floor (α : ℝ) (k : ℕ) :
    (⌊α⌋ : ℚ) ≤ α.convergent k := by
  cases k with
  | zero => simp [Real.convergent_zero]
  | succ k =>
    rw [Real.convergent_succ]
    exact le_add_of_nonneg_right (inv_nonneg.mpr
      (dz_convergent_nonneg _ (inv_nonneg.mpr (Int.fract_nonneg α)) k))

lemma dz_tail_convergent_pos (α : ℝ) (hα : Irrational α) (k : ℕ) :
    0 < ((Int.fract α)⁻¹).convergent k := by
  have hfp : 0 < Int.fract α := Int.fract_pos.mpr (hα.ne_int _)
  have hi : 1 ≤ (Int.fract α)⁻¹ := by
    rw [one_le_inv₀ hfp]
    exact (Int.fract_lt_one α).le
  have hl : (1 : ℤ) ≤ ⌊(Int.fract α)⁻¹⌋ := by
    exact Int.le_floor.mpr (by simpa using hi)
  have hl' : (1 : ℚ) ≤ (⌊(Int.fract α)⁻¹⌋ : ℤ) := by exact_mod_cast hl
  linarith [dz_convergent_ge_floor ((Int.fract α)⁻¹) k]

lemma dz_convergent_den_succ (α : ℝ) (hα : Irrational α) (k : ℕ) :
    (α.convergent (k + 1)).den = (((Int.fract α)⁻¹).convergent k).num.natAbs := by
  rw [Real.convergent_succ, Rat.intCast_add_den,
    Rat.den_inv_of_ne_zero (ne_of_gt (dz_tail_convergent_pos α hα k))]

/-- The algebraic consequence of (3) used to bound all earlier partial
quotients. The lower bound on the selected ratio comes from (1). -/
lemma dz_ratio_control (α D M : ℝ) (k j : ℕ) (hM : 0 < M)
    (hselected : 1 / M ≤ ((α.convergent k).den : ℝ) /
      (α.convergent (k + 1)).den)
    (hcomparison : ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
      D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den)) :
    ((α.convergent (j + 1)).den : ℝ) ≤ D * M * (α.convergent j).den := by
  have hd : (0 : ℝ) < (α.convergent (j + 1)).den := by
    exact_mod_cast (α.convergent (j + 1)).pos
  have hh := hselected.trans hcomparison
  rw [← mul_div_assoc] at hh
  have hh' := (div_le_div_iff₀ hM hd).mp hh
  nlinarith

/-- Rational benchmark identity instantiated with Mathlib's convergent. -/
theorem dz_convergent_root_product (α x : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    (∏ n ∈ Finset.Icc 1 (α.convergent k).den,
      ‖e x - e ((n : ℝ) * (α.convergent k : ℝ))‖) =
        ‖e (((α.convergent k).den : ℝ) * x) - 1‖ := by
  let q := α.convergent k
  change (∏ n ∈ Finset.Icc 1 q.den, ‖e x - e ((n : ℝ) * (q : ℝ))‖) = _
  have hn : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    have hqn : 0 ≤ q.num := dz_convergent_num_nonneg α hα k
    have hi : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hqn
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hi
  have he (n : ℕ) : (n : ℝ) * (q : ℝ) = (n : ℝ) * q.num.natAbs / q.den := by
    rw [hn, Rat.cast_def]
    ring
  simp_rw [he]
  exact dz_root_product x q.num.natAbs q.den q.pos q.reduced

end HRTSym
end
end
