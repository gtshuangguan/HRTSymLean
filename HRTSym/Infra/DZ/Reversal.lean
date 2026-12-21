module

public import Mathlib

public section
noncomputable section
namespace HRTSym

/-- The continuant step matrix. -/
def dzPm (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(a : ℤ), 1; 1, 0]

lemma dzPm_transpose (a : ℕ) : (dzPm a).transpose = dzPm a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dzPm]

lemma dzPm_det (a : ℕ) : (dzPm a).det = -1 := by
  simp [dzPm, Matrix.det_fin_two_of]

/-- Partial products of the step matrices for a sequence `b` (index from 0). -/
def dzR (b : ℕ → ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | l + 1 => dzR b l * dzPm (b l)

lemma dzR_zero (b : ℕ → ℕ) : dzR b 0 = 1 := by simp [dzR]

lemma dzR_det (b : ℕ → ℕ) (l : ℕ) : (dzR b l).det = (-1) ^ l := by
  induction l with
  | zero => simp [dzR]
  | succ l ih => rw [dzR, Matrix.det_mul, ih, dzPm_det]; ring

lemma dzR_eq_prod (b : ℕ → ℕ) (l : ℕ) :
    dzR b l = ((List.range l).map (fun i => dzPm (b i))).prod := by
  induction l with
  | zero => simp [dzR]
  | succ l ih => rw [dzR, ih, List.range_succ, List.map_append, List.prod_append]; simp

/-- Reversal: the product for the reversed sequence is the transpose. -/
lemma dzR_reverse (a : ℕ → ℕ) (k : ℕ) :
    dzR (fun i => a (k - i)) k = (dzR (fun i => a (i + 1)) k).transpose := by
  rw [dzR_eq_prod, dzR_eq_prod, Matrix.transpose_list_prod]
  have : ((List.range k).map (fun i => dzPm (a (k - i)))) =
      ((List.range k).map (fun i => (dzPm (a (i + 1))).transpose)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hk : i < k := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.length_map, List.length_range, dzPm_transpose]
      congr 2
      omega
  rw [this]
  simp only [List.map_map, Function.comp_def, dzPm_transpose]

section entries

variable (b : ℕ → ℕ)

lemma dzR_succ_00 (l : ℕ) : dzR b (l + 1) 0 0 = dzR b l 0 0 * b l + dzR b l 0 1 := by
  simp [dzR, Matrix.mul_apply, Fin.sum_univ_two, dzPm]
lemma dzR_succ_01 (l : ℕ) : dzR b (l + 1) 0 1 = dzR b l 0 0 := by
  simp [dzR, Matrix.mul_apply, Fin.sum_univ_two, dzPm]
lemma dzR_succ_10 (l : ℕ) : dzR b (l + 1) 1 0 = dzR b l 1 0 * b l + dzR b l 1 1 := by
  simp [dzR, Matrix.mul_apply, Fin.sum_univ_two, dzPm]
lemma dzR_succ_11 (l : ℕ) : dzR b (l + 1) 1 1 = dzR b l 1 0 := by
  simp [dzR, Matrix.mul_apply, Fin.sum_univ_two, dzPm]

lemma dzR_det_entries (l : ℕ) :
    dzR b l 0 0 * dzR b l 1 1 - dzR b l 0 1 * dzR b l 1 0 = (-1) ^ l := by
  rw [← dzR_det, Matrix.det_fin_two]

lemma dzR_coprime (l : ℕ) : IsCoprime (dzR b l 1 0) (dzR b l 0 0) := by
  have h := dzR_det_entries b l
  refine ⟨-((-1) ^ l * dzR b l 0 1), (-1) ^ l * dzR b l 1 1, ?_⟩
  have hs : ((-1 : ℤ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  calc _ = (-1 : ℤ) ^ l * (dzR b l 0 0 * dzR b l 1 1 - dzR b l 0 1 * dzR b l 1 0) := by ring
    _ = 1 := by rw [h]; exact hs

variable {b}

/-- Positivity and monotonicity of the entries. -/
lemma dzR_basic (hb : ∀ i, 1 ≤ b i) (l : ℕ) :
    1 ≤ dzR b l 0 0 ∧ 0 ≤ dzR b l 0 1 ∧ dzR b l 0 1 ≤ dzR b l 0 0 ∧
      0 ≤ dzR b l 1 0 ∧ 0 ≤ dzR b l 1 1 := by
  induction l with
  | zero => simp [dzR]
  | succ l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hbl : (1 : ℤ) ≤ b l := by exact_mod_cast hb l
    rw [dzR_succ_00, dzR_succ_01, dzR_succ_10, dzR_succ_11]
    refine ⟨by nlinarith, by linarith, by nlinarith, by nlinarith, h4⟩

lemma dzR_mono (hb : ∀ i, 1 ≤ b i) (l : ℕ) : dzR b l 0 0 ≤ dzR b (l + 1) 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dzR_basic hb l
  have hbl : (1 : ℤ) ≤ b l := by exact_mod_cast hb l
  rw [dzR_succ_00]; nlinarith

lemma dzR_two_step (hb : ∀ i, 1 ≤ b i) (l : ℕ) :
    2 * dzR b l 0 0 ≤ dzR b (l + 2) 0 0 := by
  have h1 := dzR_mono hb l
  have h2 := dzR_mono hb (l + 1)
  obtain ⟨-, -, -, -, -⟩ := dzR_basic hb (l + 1)
  have hbl : (1 : ℤ) ≤ b (l + 1) := by exact_mod_cast hb (l + 1)
  have e : dzR b (l + 2) 0 0 = dzR b (l + 1) 0 0 * b (l + 1) + dzR b l 0 0 := by
    rw [dzR_succ_00 b (l + 1), dzR_succ_01]
  rw [e]
  have := (dzR_basic hb (l + 1)).1
  nlinarith

lemma dzR_growth (hb : ∀ i, 1 ≤ b i) (l : ℕ) :
    dzR b (l + 1) 0 0 ≤ ((b l : ℤ) + 1) * dzR b l 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dzR_basic hb l
  rw [dzR_succ_00]; nlinarith

/-- Determinant relation between consecutive convergents. -/
lemma dzR_cross (l : ℕ) :
    dzR b l 0 0 * dzR b (l + 1) 1 0 - dzR b (l + 1) 0 0 * dzR b l 1 0 = (-1) ^ l := by
  rw [dzR_succ_00, dzR_succ_10]
  have := dzR_det_entries b l
  linear_combination this

/-- Convergent differences, as reals. -/
lemma dzR_diff (hb : ∀ i, 1 ≤ b i) (l : ℕ) :
    (dzR b (l + 1) 1 0 : ℝ) / dzR b (l + 1) 0 0 - (dzR b l 1 0 : ℝ) / dzR b l 0 0 =
      (-1) ^ l / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
  have h0 : (0 : ℝ) < dzR b l 0 0 := by exact_mod_cast (dzR_basic hb l).1
  have h1 : (0 : ℝ) < dzR b (l + 1) 0 0 := by exact_mod_cast (dzR_basic hb (l+1)).1
  have := dzR_cross (b := b) l
  have hr : (dzR b l 0 0 : ℝ) * dzR b (l + 1) 1 0 - dzR b (l + 1) 0 0 * dzR b l 1 0 = (-1) ^ l := by
    exact_mod_cast this
  field_simp
  linear_combination hr

end entries

section approx
variable {b : ℕ → ℕ}

lemma dzR_alt (hb : ∀ i, 1 ≤ b i) (d : ℕ) : ∀ l : ℕ,
    0 ≤ (-1 : ℝ) ^ l * ((dzR b (l + d) 1 0 : ℝ) / dzR b (l + d) 0 0 -
        (dzR b l 1 0 : ℝ) / dzR b l 0 0) ∧
    (-1 : ℝ) ^ l * ((dzR b (l + d) 1 0 : ℝ) / dzR b (l + d) 0 0 -
        (dzR b l 1 0 : ℝ) / dzR b l 0 0) ≤ 1 / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
  induction d with
  | zero =>
    intro l
    have h0 : (0 : ℝ) < dzR b l 0 0 := by exact_mod_cast (dzR_basic hb l).1
    have h1 : (0 : ℝ) < dzR b (l + 1) 0 0 := by exact_mod_cast (dzR_basic hb (l+1)).1
    simp only [add_zero, sub_self, mul_zero, le_refl, true_and]
    positivity
  | succ d ih =>
    intro l
    have e : l + (d + 1) = (l + 1) + d := by omega
    rw [e]
    obtain ⟨i1, i2⟩ := ih (l + 1)
    have hdiff := dzR_diff hb l
    have h0 : (0 : ℝ) < dzR b l 0 0 := by exact_mod_cast (dzR_basic hb l).1
    have h1 : (0 : ℝ) < dzR b (l + 1) 0 0 := by exact_mod_cast (dzR_basic hb (l+1)).1
    have h2 : (0 : ℝ) < dzR b (l + 2) 0 0 := by exact_mod_cast (dzR_basic hb (l+2)).1
    have m0 : (dzR b l 0 0 : ℝ) ≤ dzR b (l + 1) 0 0 := by exact_mod_cast dzR_mono hb l
    have m1 : (dzR b (l+1) 0 0 : ℝ) ≤ dzR b (l + 2) 0 0 := by exact_mod_cast dzR_mono hb (l+1)
    set X := (dzR b (l + 1 + d) 1 0 : ℝ) / dzR b (l + 1 + d) 0 0
    set Y := (dzR b (l + 1) 1 0 : ℝ) / dzR b (l + 1) 0 0
    set Z := (dzR b l 1 0 : ℝ) / dzR b l 0 0
    have hs : (-1 : ℝ) ^ l * (Y - Z) = 1 / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
      rw [hdiff]
      have : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
      rw [← mul_div_assoc, this]
    have hsplit : (-1 : ℝ) ^ l * (X - Z) = (-1 : ℝ) ^ l * (X - Y) + 1 / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
      rw [← hs]; ring
    have hpow : (-1 : ℝ) ^ (l + 1) = -(-1) ^ l := by rw [pow_succ]; ring
    rw [hpow] at i1 i2
    have hle : 1 / ((dzR b (l+1) 0 0 : ℝ) * dzR b (l + 1 + 1) 0 0) ≤
        1 / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul m0 m1 h1.le h1.le
    constructor
    · rw [hsplit]; nlinarith
    · rw [hsplit]; nlinarith

/-- The approximation property of the convergents `c_l/M_l` to any later one. -/
theorem dzR_approx (hb : ∀ i, 1 ≤ b i) (l m : ℕ) (hlm : l ≤ m) :
    |(dzR b m 1 0 : ℝ) / dzR b m 0 0 - (dzR b l 1 0 : ℝ) / dzR b l 0 0| ≤
      1 / ((dzR b l 0 0 : ℝ) * dzR b (l + 1) 0 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
  obtain ⟨h1, h2⟩ := dzR_alt hb d l
  set X := (dzR b (l + d) 1 0 : ℝ) / dzR b (l + d) 0 0 -
        (dzR b l 1 0 : ℝ) / dzR b l 0 0
  rcases neg_one_pow_eq_or ℝ l with h | h
  · rw [h] at h1 h2; rw [abs_le]; constructor <;> linarith
  · rw [h] at h1 h2; rw [abs_le]; constructor <;> linarith

end approx

section forward

lemma dzF_row (N a : ℕ → ℕ) (hN0 : N 0 = 1) (hN1 : N 1 = a 1)
    (hrec : ∀ n, N (n + 2) = a (n + 2) * N (n + 1) + N n) (i : ℕ) :
    dzR (fun j => a (j + 1)) (i + 1) 0 0 = N (i + 1) ∧
      dzR (fun j => a (j + 1)) (i + 1) 0 1 = N i := by
  induction i with
  | zero =>
    rw [dzR_succ_00, dzR_succ_01]
    simp [dzR, hN0, hN1]
  | succ i ih =>
    constructor
    · rw [dzR_succ_00 _ (i + 1), ih.1, ih.2, hrec]
      push_cast
      ring
    · rw [dzR_succ_01 _ (i + 1), ih.1]

/-- Reversal of the denominators: the reversed continuant has the original
denominator as `M_k` and the previous denominator as `c_k`. -/
theorem dz_reverse_ends (N a : ℕ → ℕ) (hN0 : N 0 = 1) (hN1 : N 1 = a 1)
    (hrec : ∀ n, N (n + 2) = a (n + 2) * N (n + 1) + N n) (k : ℕ) (hk : 1 ≤ k) :
    dzR (fun i => a (k - i)) k 0 0 = N k ∧ dzR (fun i => a (k - i)) k 1 0 = N (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := dzF_row N a hN0 hN1 hrec j
  rw [dzR_reverse]
  simp only [Matrix.transpose_apply]
  exact ⟨h.1, by simpa using h.2⟩

end forward

end HRTSym
end
end
