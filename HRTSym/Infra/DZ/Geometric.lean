module

public import Mathlib
public import HRTSym.Infra.DZ.Continuants

public section
noncomputable section
namespace HRTSym

/-- Two-step denominator growth gives a strict contraction of inverse square roots. -/
lemma dz_inv_sqrt_contract (a b : ℝ) (ha : 0 < a) (hab : 2 * a ≤ b) :
    (Real.sqrt b)⁻¹ ≤ (3 / 4 : ℝ) * (Real.sqrt a)⁻¹ := by
  have hb : 0 < b := by linarith
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have hsqA := Real.sq_sqrt ha.le
  have hsqB := Real.sq_sqrt hb.le
  have h : (4 : ℝ) * Real.sqrt a ≤ 3 * Real.sqrt b := by
    nlinarith [sq_nonneg (4 * Real.sqrt a - 3 * Real.sqrt b)]
  apply (mul_le_mul_iff_left₀ (mul_pos hsa hsb)).mp
  field_simp
  nlinarith

/-- Summing over both parities avoids assuming one-step geometric growth,
which does not hold for continued-fraction denominators. -/
theorem dz_inv_sqrt_sum (q : ℕ → ℝ) (L : ℕ)
    (hpos : ∀ i, 0 < q i) (hmono : ∀ i, q i ≤ q (i + 1))
    (hgrowth : ∀ i, 2 * q i ≤ q (i + 2)) :
    ∑ i ∈ Finset.range L, (Real.sqrt (q i))⁻¹ ≤
      8 * (Real.sqrt (q 0))⁻¹ := by
  induction L using Nat.strong_induction_on generalizing q with
  | ind L ih =>
    have hp : 0 < Real.sqrt (q 0) := Real.sqrt_pos.2 (hpos 0)
    rcases L with _ | L
    · simp
    rcases L with _ | L
    · simpa using (show (Real.sqrt (q 0))⁻¹ ≤ 8 * (Real.sqrt (q 0))⁻¹ by
        nlinarith [inv_pos.mpr hp])
    have ht := ih L (by omega) (fun i => q (i + 2))
      (fun i => hpos _) (fun i => hmono _) (fun i => hgrowth _)
    have hc := dz_inv_sqrt_contract (q 0) (q 2) (hpos 0) (hgrowth 0)
    have hm : (Real.sqrt (q 1))⁻¹ ≤ (Real.sqrt (q 0))⁻¹ :=
      inv_anti₀ hp (Real.sqrt_le_sqrt (hmono 0))
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.add_assoc] at *
    nlinarith

/-- Uniform summation of the block errors M²/sqrt(q_l), starting at q_0 ≥ M⁴. -/
theorem dz_block_error_sum (q : ℕ → ℝ) (L : ℕ) (M C : ℝ)
    (hC : 0 ≤ C) (hbase : M ^ 4 ≤ q 0)
    (hpos : ∀ i, 0 < q i) (hmono : ∀ i, q i ≤ q (i + 1))
    (hgrowth : ∀ i, 2 * q i ≤ q (i + 2)) :
    ∑ i ∈ Finset.range L, C * M ^ 2 / Real.sqrt (q i) ≤ 8 * C := by
  have hs := dz_inv_sqrt_sum q L hpos hmono hgrowth
  have hp := Real.sqrt_pos.2 (hpos 0)
  have hb : M ^ 2 ≤ Real.sqrt (q 0) := by
    have hsq := Real.sq_sqrt (hpos 0).le
    nlinarith [sq_nonneg (M ^ 2 - Real.sqrt (q 0)), sq_nonneg M]
  have ht : M ^ 2 * (Real.sqrt (q 0))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hp).2 hb
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  calc
    _ ≤ C * M ^ 2 * (8 * (Real.sqrt (q 0))⁻¹) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 8 * C := by nlinarith [mul_le_mul_of_nonneg_left ht hC]

/-- Summation of the main blocks, whose individual size is O(q_l^(-1/2)). -/
theorem dz_main_block_sum (q f : ℕ → ℝ) (L : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hpos : ∀ i, 0 < q i) (hmono : ∀ i, q i ≤ q (i + 1))
    (hgrowth : ∀ i, 2 * q i ≤ q (i + 2))
    (hf : ∀ i < L, |f i| ≤ C / Real.sqrt (q i)) :
    |∑ i ∈ Finset.range L, f i| ≤ 8 * C / Real.sqrt (q 0) := by
  calc
    _ ≤ ∑ i ∈ Finset.range L, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range L, C / Real.sqrt (q i) := by
      exact Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
    _ = C * ∑ i ∈ Finset.range L, (Real.sqrt (q i))⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ C * (8 * (Real.sqrt (q 0))⁻¹) :=
      mul_le_mul_of_nonneg_left (dz_inv_sqrt_sum q L hpos hmono hgrowth) hC
    _ = _ := by ring

/-- Errors in replacing irrational blocks by rational blocks remain uniform. -/
theorem dz_block_replacement_sum (q f g : ℕ → ℝ) (L : ℕ) (M C : ℝ)
    (hC : 0 ≤ C) (hbase : M ^ 4 ≤ q 0)
    (hpos : ∀ i, 0 < q i) (hmono : ∀ i, q i ≤ q (i + 1))
    (hgrowth : ∀ i, 2 * q i ≤ q (i + 2))
    (hf : ∀ i < L, |f i - g i| ≤ C * M ^ 2 / Real.sqrt (q i)) :
    |(∑ i ∈ Finset.range L, f i) - ∑ i ∈ Finset.range L, g i| ≤ 8 * C := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range L, |f i - g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range L, C * M ^ 2 / Real.sqrt (q i) :=
      Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
    _ ≤ _ := dz_block_error_sum q L M C hC hbase hpos hmono hgrowth

/-- A direct specialization to any tail of the irrational's denominators. -/
theorem dz_den_inv_sqrt_sum (α : ℝ) (hα : Irrational α) (k L : ℕ) :
    ∑ i ∈ Finset.range L, (Real.sqrt ((α.convergent (k + i)).den : ℝ))⁻¹ ≤
      8 * (Real.sqrt ((α.convergent k).den : ℝ))⁻¹ := by
  apply dz_inv_sqrt_sum (fun i => ((α.convergent (k + i)).den : ℝ)) L
  · intro i
    exact_mod_cast (α.convergent (k + i)).pos
  · intro i
    exact_mod_cast (show (α.convergent (k + i)).den ≤
      (α.convergent (k + (i + 1))).den by
        simpa [Nat.add_assoc] using dz_convergent_den_mono α hα (k + i))
  · intro i
    exact_mod_cast (show 2 * (α.convergent (k + i)).den ≤
      (α.convergent (k + (i + 2))).den by
        simpa [Nat.add_assoc] using dz_den_two_step α hα (k + i))

end HRTSym
end
end
