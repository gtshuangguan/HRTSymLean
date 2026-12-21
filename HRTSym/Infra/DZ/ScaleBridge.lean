module

public import Mathlib
public import HRTSym.Infra.DZ.Continuants
public import HRTSym.Infra.DZ.Convergent

public section
noncomputable section
namespace HRTSym

/-- DZ's scale is strictly positive because an irrational is not a convergent. -/
lemma dz_scale_pos (α : ℝ) (hα : Irrational α) (k : ℕ) :
    0 < 1 / (((α.convergent k).den : ℝ) ^ 2 *
      |α - (α.convergent k : ℝ)|) := by
  have he : 0 < |α - (α.convergent k : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat _))
  have hn : (0 : ℝ) < (α.convergent k).den := by
    exact_mod_cast (α.convergent k).pos
  positivity

/-- The normalized error is bounded by the selected denominator ratio. -/
lemma dz_normalized_error_le (α : ℝ) (hα : Irrational α) (k : ℕ) :
    ((α.convergent k).den : ℝ) ^ 2 * |α - (α.convergent k : ℝ)| ≤
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den := by
  have hn : (0 : ℝ) < (α.convergent k).den := by
    exact_mod_cast (α.convergent k).pos
  have hq : (0 : ℝ) < (α.convergent (k + 1)).den := by
    exact_mod_cast (α.convergent (k + 1)).pos
  calc
    _ ≤ ((α.convergent k).den : ℝ) ^ 2 *
        (1 / (((α.convergent k).den : ℝ) * (α.convergent (k + 1)).den)) :=
      mul_le_mul_of_nonneg_left (dz_convergent_approx α hα k) (sq_nonneg _)
    _ = _ := by field_simp

/-- The scale M is at least one, including the initial convergent. -/
theorem dz_scale_ge_one (α : ℝ) (hα : Irrational α) (k : ℕ) :
    1 ≤ 1 / (((α.convergent k).den : ℝ) ^ 2 *
      |α - (α.convergent k : ℝ)|) := by
  have he : 0 < |α - (α.convergent k : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat _))
  have hn : (0 : ℝ) < (α.convergent k).den := by
    exact_mod_cast (α.convergent k).pos
  have hq : (0 : ℝ) < (α.convergent (k + 1)).den := by
    exact_mod_cast (α.convergent (k + 1)).pos
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hn) he)).mpr
  have hratio : ((α.convergent k).den : ℝ) /
      (α.convergent (k + 1)).den ≤ 1 := by
    apply (div_le_one hq).mpr
    exact_mod_cast dz_convergent_den_mono α hα k
  simpa using (dz_normalized_error_le α hα k).trans hratio

/-- Equation (3) controls every earlier denominator step by D times M. -/
theorem dz_scale_den_control (α : ℝ) (hα : Irrational α) (D : ℝ)
    (k j : ℕ)
    (hcomparison : ((α.convergent k).den : ℝ) /
      (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den)) :
    ((α.convergent (j + 1)).den : ℝ) ≤
      D * (1 / (((α.convergent k).den : ℝ) ^ 2 *
        |α - (α.convergent k : ℝ)|)) * (α.convergent j).den := by
  apply dz_ratio_control α D _ k j (dz_scale_pos α hα k) _ hcomparison
  rw [one_div_one_div]
  exact dz_normalized_error_le α hα k

/-- The positive integer in the shared numerator/denominator recurrence is
bounded by the same scale. The initial partial quotient is handled separately. -/
theorem dz_scale_partial_quotient (α : ℝ) (hα : Irrational α) (D : ℝ)
    (k j : ℕ)
    (hcomparison : ((α.convergent k).den : ℝ) /
      (α.convergent (k + 1)).den ≤
        D * (((α.convergent (j + 1)).den : ℝ) /
          (α.convergent (j + 2)).den)) :
    ∃ a : ℤ, 1 ≤ a ∧
      (α.convergent (j + 2)).num = a * (α.convergent (j + 1)).num +
        (α.convergent j).num ∧
      ((α.convergent (j + 2)).den : ℤ) = a * (α.convergent (j + 1)).den +
        (α.convergent j).den ∧
      (a : ℝ) ≤ D * (1 / (((α.convergent k).den : ℝ) ^ 2 *
        |α - (α.convergent k : ℝ)|)) := by
  obtain ⟨a, ha, hp, hq⟩ := dz_convergent_recurrence α hα j
  refine ⟨a, ha, hp, hq, ?_⟩
  have hc := dz_scale_den_control α hα D k (j + 1) hcomparison
  have hqr : ((α.convergent (j + 2)).den : ℝ) =
      (a : ℝ) * (α.convergent (j + 1)).den + (α.convergent j).den := by
    exact_mod_cast hq
  have hn : (0 : ℝ) < (α.convergent (j + 1)).den := by
    exact_mod_cast (α.convergent (j + 1)).pos
  have hz : (0 : ℝ) ≤ (α.convergent j).den := by positivity
  rw [hqr] at hc
  exact (mul_le_mul_iff_left₀ hn).mp (by nlinarith)

end HRTSym
end
end
