module

public import Mathlib
public import HRTSym.Frozen.Defs.DistInt

public section
noncomputable section
namespace HRTSym

/-- The two distances to the endpoints of a unit interval bound distInt. -/
lemma dz_distInt_le_fract (x : ℝ) :
    distInt x ≤ Int.fract x ∧ distInt x ≤ 1 - Int.fract x := by
  simp only [distInt, abs_sub_round_eq_min]
  exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- A perturbation smaller than the distance to the integer lattice cannot
cross an integer. This supplies the shared-constant step in DZ's good blocks. -/
theorem dz_fract_stability (x h : ℝ) (hh : |h| < distInt x) :
    ⌊x + h⌋ = ⌊x⌋ ∧ Int.fract (x + h) - Int.fract x = h := by
  obtain ⟨hl, hu⟩ := dz_distInt_le_fract x
  obtain ⟨ha, hb⟩ := abs_lt.mp hh
  have hf : ⌊x + h⌋ = ⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    change distInt x ≤ x - (⌊x⌋ : ℝ) at hl
    change distInt x ≤ 1 - (x - (⌊x⌋ : ℝ)) at hu
    constructor <;> linarith
  refine ⟨hf, ?_⟩
  simp only [Int.fract, hf]
  ring

theorem dz_fract_stability_bound (x h ε : ℝ)
    (hh : |h| ≤ ε) (hx : ε < distInt x) :
    |Int.fract (x + h) - Int.fract x| ≤ ε := by
  rw [(dz_fract_stability x h (hh.trans_lt hx)).2]
  exact hh

/-- Across an exceptional crossing the fractional-part difference remains
bounded by one, independently of the size of the perturbation. -/
lemma dz_fract_difference_le_one (x y : ℝ) :
    |Int.fract x - Int.fract y| ≤ 1 := by
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hy0 := Int.fract_nonneg y
  have hy1 := Int.fract_lt_one y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Good/exceptional splitting for a weighted block. The exceptional set can
subsequently be bounded by counting rational grid points near integers. -/
theorem dz_fract_block_error {ι : Type*} (s : Finset ι) (x h w : ι → ℝ)
    (ε : ℝ) (hh : ∀ i ∈ s, |h i| ≤ ε) :
    |∑ i ∈ s, w i * (Int.fract (x i + h i) - Int.fract (x i))| ≤
      ∑ i ∈ s, |w i| * (if ε < distInt (x i) then ε else 1) := by
  classical
  calc
    _ ≤ ∑ i ∈ s, |w i * (Int.fract (x i + h i) - Int.fract (x i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      split_ifs with hx
      · exact dz_fract_stability_bound _ _ ε (hh i hi) hx
      · exact dz_fract_difference_le_one _ _

end HRTSym
end
end
