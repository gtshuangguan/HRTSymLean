module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- Pairing opposite residue classes removes the harmonic divergence.
This pointwise estimate is designed to telescope over complete blocks. -/
lemma dz_reciprocal_pair (M q a b : ℝ) (hM : 0 < M) (hq : 1 ≤ q)
    (ha : q * M ≤ a) (hb : q * M ≤ b) (hab : |a - b| ≤ M) :
    |a⁻¹ - b⁻¹| ≤ (2 / M) * (q⁻¹ - (q + 1)⁻¹) := by
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hq0 hM) ha
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hq0 hM) hb
  have he : |a⁻¹ - b⁻¹| = |a - b| / (a * b) := by
    rw [show a⁻¹ - b⁻¹ = -(a - b) / (a * b) by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos ha0 hb0)]
  have hp : (q * M) * (q * M) ≤ a * b :=
    mul_le_mul ha hb (mul_pos hq0 hM).le ha0.le
  rw [he]
  calc
    _ ≤ M / ((q * M) * (q * M)) :=
      div_le_div₀ hM.le hab (by positivity) hp
    _ ≤ (2 / M) * (q⁻¹ - (q + 1)⁻¹) := by
      have hq1 : 0 < q + 1 := by linarith
      field_simp
      nlinarith [sq_pos_of_pos hM]

/-- Uniform bound for paired complete blocks starting at Q. -/
theorem dz_paired_blocks (M : ℝ) (Q T : ℕ) (a b : ℕ → ℝ)
    (hM : 0 < M) (hQ : 0 < Q)
    (ha : ∀ i < T, ((Q + i : ℕ) : ℝ) * M ≤ a i)
    (hb : ∀ i < T, ((Q + i : ℕ) : ℝ) * M ≤ b i)
    (hab : ∀ i < T, |a i - b i| ≤ M) :
    |∑ i ∈ Finset.range T, ((a i)⁻¹ - (b i)⁻¹)| ≤ 2 / (M * Q) := by
  have ht : (∑ i ∈ Finset.range T,
      (((Q + i : ℕ) : ℝ)⁻¹ - ((Q + i : ℕ) + 1 : ℝ)⁻¹)) =
      (Q : ℝ)⁻¹ - ((Q + T : ℕ) : ℝ)⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_zero, add_zero, Nat.cast_one, add_assoc]
      using (Finset.sum_range_sub' (fun i : ℕ => ((Q + i : ℕ) : ℝ)⁻¹) T)
  calc
    _ ≤ ∑ i ∈ Finset.range T, |(a i)⁻¹ - (b i)⁻¹| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range T, (2 / M) *
        (((Q + i : ℕ) : ℝ)⁻¹ - ((Q + i : ℕ) + 1 : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact dz_reciprocal_pair M ((Q + i : ℕ) : ℝ) (a i) (b i) hM
        (by exact_mod_cast (show 1 ≤ Q + i by omega))
        (ha i hi') (hb i hi') (hab i hi')
    _ = (2 / M) * ((Q : ℝ)⁻¹ - ((Q + T : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum, ht]
    _ ≤ (2 / M) * (Q : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ ((Q + T : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    _ = 2 / (M * Q) := by ring

/-- Explicit cancellation between residue r and its opposite residue M-r.
No logarithm of the number of blocks appears in this bound. -/
theorem dz_opposite_residue_blocks (M r : ℝ) (Q T : ℕ)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hrM : r ≤ M) (hQ : 0 < Q) :
    |∑ i ∈ Finset.range T,
      ((((Q + i : ℕ) : ℝ) * M + r)⁻¹ -
        (((Q + i : ℕ) : ℝ) * M + M - r)⁻¹)| ≤ 2 / (M * Q) := by
  apply dz_paired_blocks M Q T _ _ hM hQ
  · intro i hi
    linarith
  · intro i hi
    linarith
  · intro i hi
    apply abs_le.mpr
    constructor <;> linarith

/-- One unmatched boundary term is harmless. This is the form required when
a symmetric integer cutoff intersects opposite residue classes differently. -/
theorem dz_paired_blocks_boundary (M : ℝ) (Q T U : ℕ) (a b : ℕ → ℝ)
    (hM : 0 < M) (hQ : 0 < Q) (hTU : T ≤ U + 1 ∧ U ≤ T + 1)
    (ha : ∀ i ≤ max T U, ((Q + i : ℕ) : ℝ) * M ≤ a i)
    (hb : ∀ i ≤ max T U, ((Q + i : ℕ) : ℝ) * M ≤ b i)
    (hab : ∀ i < min T U, |a i - b i| ≤ M) :
    |(∑ i ∈ Finset.range T, (a i)⁻¹) -
      ∑ i ∈ Finset.range U, (b i)⁻¹| ≤ 3 / (M * Q) := by
  have hMQ : 0 < M * (Q : ℝ) := mul_pos hM (by exact_mod_cast hQ)
  have habound (i : ℕ) (hi : i ≤ max T U) : |(a i)⁻¹| ≤ 1 / (M * Q) := by
    have hbase : M * (Q : ℝ) ≤ a i := by
      have h := ha i hi
      push_cast at h
      nlinarith
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hMQ hbase)), one_div]
    exact inv_anti₀ hMQ hbase
  have hbbound (i : ℕ) (hi : i ≤ max T U) : |(b i)⁻¹| ≤ 1 / (M * Q) := by
    have hbase : M * (Q : ℝ) ≤ b i := by
      have h := hb i hi
      push_cast at h
      nlinarith
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hMQ hbase)), one_div]
    exact inv_anti₀ hMQ hbase
  have hcommon (V : ℕ) (hV : V ≤ min T U) :
      |(∑ i ∈ Finset.range V, (a i)⁻¹) -
        ∑ i ∈ Finset.range V, (b i)⁻¹| ≤ 2 / (M * Q) := by
    rw [← Finset.sum_sub_distrib]
    apply dz_paired_blocks M Q V a b hM hQ
    · intro i hi
      exact ha i (by omega)
    · intro i hi
      exact hb i (by omega)
    · intro i hi
      exact hab i (by omega)
  rcases lt_trichotomy T U with hlt | heq | hgt
  · have heq : U = T + 1 := by omega
    have hc := hcommon T (by omega)
    have hb' := hbbound T (by omega)
    rw [heq, Finset.sum_range_succ]
    calc
      _ = |((∑ i ∈ Finset.range T, (a i)⁻¹) -
          ∑ i ∈ Finset.range T, (b i)⁻¹) - (b T)⁻¹| := by congr 1; ring
      _ ≤ |(∑ i ∈ Finset.range T, (a i)⁻¹) -
          ∑ i ∈ Finset.range T, (b i)⁻¹| + |(b T)⁻¹| := abs_sub _ _
      _ ≤ 2 / (M * Q) + 1 / (M * Q) := add_le_add hc hb'
      _ = _ := by ring
  · subst U
    have hc := hcommon T (by simp)
    exact hc.trans (div_le_div_of_nonneg_right (by norm_num) hMQ.le)
  · have heq : T = U + 1 := by omega
    have hc := hcommon U (by omega)
    have ha' := habound U (by omega)
    rw [heq, Finset.sum_range_succ]
    calc
      _ = |((∑ i ∈ Finset.range U, (a i)⁻¹) -
          ∑ i ∈ Finset.range U, (b i)⁻¹) + (a U)⁻¹| := by congr 1; ring
      _ ≤ |(∑ i ∈ Finset.range U, (a i)⁻¹) -
          ∑ i ∈ Finset.range U, (b i)⁻¹| + |(a U)⁻¹| := abs_add_le _ _
      _ ≤ 2 / (M * Q) + 1 / (M * Q) := add_le_add hc ha'
      _ = _ := by ring

end HRTSym
end
end
