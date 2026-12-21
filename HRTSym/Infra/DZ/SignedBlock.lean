module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- Rational fractional-part weights are constant on integer residue classes. -/
lemma dz_fract_residue (u : ℝ) (c j M : ℤ) (hM : M ≠ 0) :
    Int.fract (u + (c : ℝ) * j / M) =
      Int.fract (u + (c : ℝ) * ((j % M : ℤ) : ℝ) / M) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨c * (j / M), ?_⟩
  have hj : (j : ℝ) = (j % M : ℤ) + (M : ℝ) * (j / M : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv j M).symm
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [Int.cast_mul]
  field_simp
  linear_combination (c : ℝ) * hj

/-- Grouping both signs together is essential: the hypothesis is a signed
reciprocal sum in each residue class, rather than a sum of absolute values. -/
theorem dz_weighted_residue_sum (s : Finset ℤ) (M : ℤ) (hM : 0 < M)
    (u : ℝ) (c : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hres : ∀ r ∈ Finset.Ico (0 : ℤ) M,
      |∑ j ∈ s.filter (fun j => j % M = r), (j : ℝ)⁻¹| ≤ B) :
    |∑ j ∈ s, Int.fract (u + (c : ℝ) * j / M) / j| ≤
      (M : ℝ) * B := by
  classical
  have hm : M ≠ 0 := ne_of_gt hM
  have hmaps : ∀ j ∈ s, j % M ∈ Finset.Ico (0 : ℤ) M := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg j hm, Int.emod_lt_of_pos j hM⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M,
        |∑ j ∈ s.filter (fun j => j % M = r),
          Int.fract (u + (c : ℝ) * j / M) / j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, B := by
      apply Finset.sum_le_sum
      intro r hr
      have he : (∑ j ∈ s.filter (fun j => j % M = r),
          Int.fract (u + (c : ℝ) * j / M) / j) =
          Int.fract (u + (c : ℝ) * r / M) *
            ∑ j ∈ s.filter (fun j => j % M = r), (j : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [dz_fract_residue u c j M hm, (Finset.mem_filter.mp hj).2]
        exact div_eq_mul_inv _ _
      rw [he, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      calc
        _ ≤ Int.fract (u + (c : ℝ) * r / M) * B :=
          mul_le_mul_of_nonneg_left (hres r hr) (Int.fract_nonneg _)
        _ ≤ B := by nlinarith [Int.fract_lt_one (u + (c : ℝ) * r / M)]
    _ = _ := by
      simp only [Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg hM.le

end HRTSym
end
end
