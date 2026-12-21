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

end HRTSym
end
end
