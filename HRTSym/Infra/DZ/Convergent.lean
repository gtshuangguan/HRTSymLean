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

end HRTSym
end
end
