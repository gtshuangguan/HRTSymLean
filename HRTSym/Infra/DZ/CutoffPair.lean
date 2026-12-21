module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- Interlacing positive progressions cancel uniformly, regardless of the
number of terms. The starting point need not be a multiple of the step. -/
lemma dz_interlaced_reciprocals (a b M : ℝ) (T : ℕ)
    (ha : 0 < a) (hM : 0 ≤ M) (hab : a ≤ b) (hba : b ≤ a + M) :
    0 ≤ (∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
      ∑ i ∈ Finset.range T, (b + i * M)⁻¹ ∧
    (∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
      ∑ i ∈ Finset.range T, (b + i * M)⁻¹ ≤
        a⁻¹ - (a + T * M)⁻¹ := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have hp : 0 < a + (i : ℝ) * M := by positivity
    exact sub_nonneg.mpr (inv_anti₀ hp (by linarith))
  · calc
      _ ≤ ∑ i ∈ Finset.range T,
          ((a + i * M)⁻¹ - (a + (i + 1 : ℕ) * M)⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp : 0 < b + (i : ℝ) * M := by
          have : 0 < b := lt_of_lt_of_le ha hab
          positivity
        apply sub_le_sub_left
        apply inv_anti₀ hp
        push_cast
        nlinarith
      _ = _ := by
        simpa using Finset.sum_range_sub' (fun i : ℕ => (a + (i : ℝ) * M)⁻¹) T

/-- Equal-length progressions, with first elements in a common interval of
length M. This permits an arbitrary lower cutoff in a residue class. -/
theorem dz_progression_pair (A a b M : ℝ) (T : ℕ)
    (hA : 0 < A) (hM : 0 ≤ M) (ha : A ≤ a) (hb : A ≤ b)
    (hab : |a - b| ≤ M) :
    |(∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
      ∑ i ∈ Finset.range T, (b + i * M)⁻¹| ≤ A⁻¹ := by
  have ha0 := lt_of_lt_of_le hA ha
  have hb0 := lt_of_lt_of_le hA hb
  have hab' := abs_le.mp hab
  rcases le_total a b with h | h
  · obtain ⟨hl, hu⟩ := dz_interlaced_reciprocals a b M T ha0 hM h (by linarith)
    rw [abs_of_nonneg hl]
    have ht : 0 ≤ (a + (T : ℝ) * M)⁻¹ := by positivity
    exact (hu.trans (by linarith)).trans (inv_anti₀ hA ha)
  · obtain ⟨hl, hu⟩ := dz_interlaced_reciprocals b a M T hb0 hM h (by linarith)
    rw [abs_sub_comm, abs_of_nonneg hl]
    have ht : 0 ≤ (b + (T : ℝ) * M)⁻¹ := by positivity
    exact (hu.trans (by linarith)).trans (inv_anti₀ hA hb)

/-- Arbitrary upper cutoffs in the two interlacing progressions leave at
most one unmatched endpoint. Together with the preceding lemma, this handles
both endpoints of a symmetric annulus without a harmonic loss. -/
theorem dz_progression_pair_cutoff (A a b M : ℝ) (T U : ℕ)
    (hA : 0 < A) (hM : 0 ≤ M) (ha : A ≤ a) (hb : A ≤ b)
    (hab : |a - b| ≤ M) (hTU : T ≤ U + 1 ∧ U ≤ T + 1) :
    |(∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
      ∑ i ∈ Finset.range U, (b + i * M)⁻¹| ≤ 2 / A := by
  have hbound (c : ℝ) (hc : A ≤ c) (i : ℕ) : |(c + i * M)⁻¹| ≤ A⁻¹ := by
    have hc0 : 0 < c := lt_of_lt_of_le hA hc
    rw [abs_of_pos (by positivity)]
    exact inv_anti₀ hA (by nlinarith [mul_nonneg (Nat.cast_nonneg i) hM])
  have hp := dz_progression_pair A a b M (min T U) hA hM ha hb hab
  rcases lt_trichotomy T U with h | h | h
  · have he : U = T + 1 := by omega
    simp only [min_eq_left (Nat.le_of_lt h)] at hp
    rw [he, Finset.sum_range_succ]
    calc
      _ = |((∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
          ∑ i ∈ Finset.range T, (b + i * M)⁻¹) - (b + T * M)⁻¹| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ A⁻¹ + A⁻¹ := add_le_add hp (hbound b hb T)
      _ = _ := by ring
  · subst U
    simpa only [min_self] using hp.trans (show A⁻¹ ≤ 2 / A by
      rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hA])
  · have he : T = U + 1 := by omega
    simp only [min_eq_right (Nat.le_of_lt h)] at hp
    rw [he, Finset.sum_range_succ]
    calc
      _ = |((∑ i ∈ Finset.range U, (a + i * M)⁻¹) -
          ∑ i ∈ Finset.range U, (b + i * M)⁻¹) + (a + U * M)⁻¹| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ A⁻¹ + A⁻¹ := add_le_add hp (hbound a ha U)
      _ = _ := by ring

/-- A common geometric cutoff forces the two lengths to differ by at most
one; this is proved rather than imposed as a residue-sum hypothesis. -/
lemma dz_progression_cutoff_lengths (a b M P : ℝ) (T U : ℕ)
    (hab : |a - b| ≤ M)
    (hT : ∀ i < T, a + i * M ≤ P)
    (hU : ∀ i < U, b + i * M ≤ P)
    (hTnext : P < a + T * M) (hUnext : P < b + U * M) :
    T ≤ U + 1 ∧ U ≤ T + 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hab
  constructor
  · by_contra h
    have ht := hT (U + 1) (by omega)
    push_cast at ht
    nlinarith
  · by_contra h
    have hu' := hU (T + 1) (by omega)
    push_cast at hu'
    nlinarith

/-- Uniform cancellation for arithmetic progressions truncated at the same
upper endpoint, allowing an arbitrary common positive lower endpoint. -/
theorem dz_progression_annulus (A a b M P : ℝ) (T U : ℕ)
    (hA : 0 < A) (hM : 0 ≤ M) (ha : A ≤ a) (hb : A ≤ b)
    (hab : |a - b| ≤ M)
    (hT : ∀ i < T, a + i * M ≤ P)
    (hU : ∀ i < U, b + i * M ≤ P)
    (hTnext : P < a + T * M) (hUnext : P < b + U * M) :
    |(∑ i ∈ Finset.range T, (a + i * M)⁻¹) -
      ∑ i ∈ Finset.range U, (b + i * M)⁻¹| ≤ 2 / A := by
  exact dz_progression_pair_cutoff A a b M T U hA hM ha hb hab
    (dz_progression_cutoff_lengths a b M P T U hab hT hU hTnext hUnext)

end HRTSym
end
end
