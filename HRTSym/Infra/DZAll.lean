module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt

public section
noncomputable section
namespace HRTSym

lemma par_distInt_add_int (x : ℝ) (m : ℤ) :
    distInt (x + m) = distInt x := by
  simp only [distInt, round_add_intCast, Int.cast_add]
  congr 1
  ring

lemma par_distInt_sub_int (x : ℝ) (m : ℤ) :
    distInt (x - m) = distInt x := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using par_distInt_add_int x (-m)

lemma par_distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc
      distInt (-x) ≤ |(-x) - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = distInt x := by simp only [Int.cast_neg, distInt, neg_sub_neg, abs_sub_comm]
  · calc
      distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = distInt (-x) := by
        simp only [Int.cast_neg, distInt]
        rw [← abs_neg]
        congr 1
        ring

lemma par_distInt_fract (x : ℝ) : distInt (Int.fract x) = distInt x := by
  exact par_distInt_sub_int x ⌊x⌋

lemma par_e_add_int (x : ℝ) (m : ℤ) : e (x + m) = e x := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hm : Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hm, mul_one]

lemma par_e_sub_int (x : ℝ) (m : ℤ) : e (x - m) = e x := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using par_e_add_int x (-m)

lemma par_e_fract (x : ℝ) : e (Int.fract x) = e x :=
  par_e_sub_int x ⌊x⌋

lemma par_e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma par_e_mul_fract (a : ℝ) (n : ℕ) : e (Int.fract a * n) = e (a * n) := by
  have h : Int.fract a * n = a * n - ((⌊a⌋ * (n : ℤ) : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [h, par_e_sub_int]

lemma par_distInt_mul_fract (a x : ℝ) (n : ℕ) :
    distInt (x - (n : ℝ) * Int.fract a) = distInt (x - (n : ℝ) * a) := by
  have h : x - (n : ℝ) * Int.fract a =
      x - (n : ℝ) * a + (((n : ℤ) * ⌊a⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [h, par_distInt_add_int]

lemma par_reflection_product (a x : ℝ) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract (-x)) - e ((1 - a) * (n : ℝ))‖) =
      ∏ n ∈ Finset.Icc 1 N, ‖e x - e (a * (n : ℝ))‖ := by
  apply Finset.prod_congr rfl
  intro n hn
  rw [par_e_fract]
  have h : (1 - a) * (n : ℝ) = -(a * (n : ℝ)) + ((n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, par_e_add_int, par_e_neg, par_e_neg, ← star_sub, norm_star]

lemma par_reflection_separation (a x δ : ℝ) (N : ℕ) (hN : 0 < N)
    (hsep : δ / (N : ℝ) ≤ distInt x / (N : ℝ) ∧
      ∀ n ∈ Finset.Icc 1 N,
        δ / (N : ℝ) ≤ distInt (x - (n : ℝ) * a) ∧
        δ / (N : ℝ) ≤ distInt (x - (n : ℝ) / (N : ℝ))) :
    δ / (N : ℝ) ≤ distInt (Int.fract (-x)) / (N : ℝ) ∧
      ∀ n ∈ Finset.Icc 1 N,
        δ / (N : ℝ) ≤ distInt (Int.fract (-x) - (n : ℝ) * (1-a)) ∧
        δ / (N : ℝ) ≤ distInt (Int.fract (-x) - (n : ℝ) / (N : ℝ)) := by
  constructor
  · simpa only [par_distInt_fract, par_distInt_neg] using hsep.1
  intro n hn
  have hfract (t : ℝ) : distInt (Int.fract (-x) - t) = distInt (-x - t) := by
    rw [show Int.fract (-x) - t = -x - t - (⌊-x⌋ : ℝ) by rw [Int.fract]; ring,
      par_distInt_sub_int]
  constructor
  · rw [hfract]
    rw [show -x - (n : ℝ) * (1-a) = -(x - (n : ℝ)*a) - ((n : ℤ) : ℝ) by
      push_cast; ring, par_distInt_sub_int, par_distInt_neg]
    exact (hsep.2 n hn).1
  · rw [hfract]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    by_cases hnN : n = N
    · subst n
      rw [div_self hNr, ← Int.cast_one, par_distInt_sub_int, par_distInt_neg]
      have hs := (hsep.2 N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2
      rw [div_self hNr] at hs
      have hi : distInt (x - 1) = distInt x := by simpa using par_distInt_sub_int x 1
      rwa [hi] at hs
    · have hn' : N - n ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      have hs := (hsep.2 (N-n) hn').2
      have heq : -x - (n : ℝ)/(N : ℝ) =
          -(x - ((N-n : ℕ) : ℝ)/(N : ℝ)) - (1 : ℤ) := by
        rw [Nat.cast_sub (Finset.mem_Icc.mp hn).2]
        push_cast
        field_simp
        ring
      rw [heq, par_distInt_sub_int, par_distInt_neg]
      exact hs

lemma par_convergent_nonneg (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ t.convergent k := by
  induction k generalizing t with
  | zero => simpa [Real.convergent_zero] using Int.floor_nonneg.mpr ht
  | succ k ih =>
      rw [Real.convergent_succ]
      exact add_nonneg (by exact_mod_cast Int.floor_nonneg.mpr ht)
        (inv_nonneg.mpr (ih _ (inv_nonneg.mpr (Int.fract_nonneg _))))

lemma par_floor_le_convergent (t : ℝ) (k : ℕ) :
    (⌊t⌋ : ℚ) ≤ t.convergent k := by
  cases k with
  | zero => simp [Real.convergent_zero]
  | succ k =>
      rw [Real.convergent_succ]
      exact le_add_of_nonneg_right (inv_nonneg.mpr
        (par_convergent_nonneg _ (inv_nonneg.mpr (Int.fract_nonneg _)) _))

lemma par_convergent_sub_int (t : ℝ) (m : ℤ) (k : ℕ) :
    (t - m).convergent k = t.convergent k - (m : ℚ) := by
  cases k with
  | zero => simp [Real.convergent_zero, Int.floor_sub_intCast]
  | succ k =>
      rw [Real.convergent_succ, Real.convergent_succ,
        Int.fract_sub_intCast, Int.floor_sub_intCast]
      push_cast
      ring

lemma par_den_fract (a : ℝ) (k : ℕ) :
    ((Int.fract a).convergent k).den = (a.convergent k).den := by
  change ((a - (⌊a⌋ : ℝ)).convergent k).den = _
  rw [par_convergent_sub_int, Rat.sub_intCast_den]

/-- Reflection inserts one continued-fraction digit when `t < 1/2`. -/
lemma par_convergent_reflect (t : ℝ) (ht0 : 0 < t) (ht : t < 1/2) (k : ℕ) :
    (1-t).convergent (k+2) = 1 - t.convergent (k+1) := by
  have ht1 : t < 1 := by linarith
  have hf : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht0.le, ht1⟩
  have hb : ⌊1-t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  have hu : ⌊(1-t)⁻¹⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa using (one_le_inv₀ (by linarith : 0 < 1-t)).mpr (by linarith : 1-t ≤ 1)
    · rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < 1-t)]
      norm_num
      linarith
  have hv : (2 : ℝ) ≤ t⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht0]
    linarith
  have hvfloor : (2 : ℤ) ≤ ⌊t⁻¹⌋ := Int.le_floor.mpr (by exact hv)
  have hq : (2 : ℚ) ≤ (t⁻¹).convergent k := by
    have hh : (2 : ℚ) ≤ (⌊t⁻¹⌋ : ℚ) := by exact_mod_cast hvfloor
    exact hh.trans (par_floor_le_convergent _ _)
  have hid : (Int.fract ((1-t)⁻¹))⁻¹ = t⁻¹ - 1 := by
    rw [Int.fract, hu]
    push_cast
    field_simp [ht0.ne', (show 1-t ≠ 0 by linarith)]
    ; ring
  rw [Real.convergent_succ, Real.convergent_succ t,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
    Int.fract_eq_self.mpr ⟨ht0.le, ht1⟩, hb, hf]
  simp only [Rat.intCast_zero, zero_add]
  rw [Real.convergent_succ, hu, hid]
  have hsub : (t⁻¹ - 1).convergent k = (t⁻¹).convergent k - 1 := by
    simpa using par_convergent_sub_int (t⁻¹) 1 k
  rw [hsub]
  norm_num
  have hq0 : (t⁻¹).convergent k ≠ 0 := by linarith
  have hq1 : (t⁻¹).convergent k - 1 ≠ 0 := by linarith
  field_simp [hq0, hq1]
  ; ring

lemma par_den_reflect (t : ℝ) (ht0 : 0 < t) (ht : t < 1/2) (k : ℕ) :
    ((1-t).convergent (k+2)).den = (t.convergent (k+1)).den := by
  rw [par_convergent_reflect t ht0 ht, show (1 - t.convergent (k+1)).den = (t.convergent (k+1)).den from by simpa using Rat.intCast_sub_den (1 : ℤ) (t.convergent (k+1))]

lemma par_den_reflect_up (t : ℝ) (ht0 : 0 < t) (ht : t < 1/2)
    (k : ℕ) (hk : 1 ≤ k) :
    ((1-t).convergent (k+1)).den = (t.convergent k).den := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact par_den_reflect t ht0 ht j

lemma par_den_reflect_down (t : ℝ) (ht : 1/2 < t) (ht1 : t < 1)
    (k : ℕ) (hk : 2 ≤ k) :
    ((1-t).convergent (k-1)).den = (t.convergent k).den := by
  have hh := par_den_reflect_up (1-t) (by linarith) (by linarith) (k-1) (by omega)
  rw [show 1-(1-t) = t by ring, show k-1+1 = k by omega] at hh
  exact hh.symm

lemma par_ratio_pos (t : ℝ) (k : ℕ) :
    0 < ((t.convergent k).den : ℝ) / (t.convergent (k+1)).den := by
  exact div_pos (by exact_mod_cast Rat.den_pos _) (by exact_mod_cast Rat.den_pos _)

section DZ
variable (hDZ : ∀ (α : ℝ), Irrational α → 0 < α → α < 1 → ∀ (E : Set ℕ)
    (D : ℝ),
    (∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den)) →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 100 →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, Odd k → 100 < (α.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (α.convergent k).den ≤ distInt x / (α.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (α.convergent k).den,
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) * α) ∧
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) / ((α.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ≤ c₁)

include hDZ

lemma par_even_unit (t : ℝ) (ht : Irrational t) (ht0 : 0 < t) (ht1 : t < 1)
    (E : Set ℕ) (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((t.convergent k).den : ℝ) / (t.convergent (k+1)).den ≤
        D * (((t.convergent j).den : ℝ) / (t.convergent (j+1)).den))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1/100) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, Even k → 100 < (t.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (t.convergent k).den ≤ distInt x / (t.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (t.convergent k).den,
              δ / (t.convergent k).den ≤ distInt (x - (n : ℝ) * t) ∧
              δ / (t.convergent k).den ≤ distInt (x - (n : ℝ) / ((t.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (t.convergent k).den, ‖e x - e (t * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (t.convergent k).den, ‖e x - e (t * (n : ℝ))‖ ≤ c₁ := by
  have hb : Irrational (1-t) := by simpa using ht.ratCast_sub 1
  have hb0 : 0 < 1-t := by linarith
  have hb1 : 1-t < 1 := by linarith
  have hk2 (k : ℕ) (he : Even k) (hn : 100 < (t.convergent k).den) : 2 ≤ k := by
    have hk0 : k ≠ 0 := by
      intro hk
      subst k
      simpa [Real.convergent_zero] using hn
    obtain ⟨j, hj⟩ := he
    omega
  have hxmem (x : ℝ) : Int.fract (-x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rcases lt_or_gt_of_ne (show t ≠ 1/2 by
    intro h
    exact ht.ne_rat (1/2) (by simpa using h)) with hlt | hgt
  · let F : Set ℕ := {l | ∃ k ∈ E, 2 ≤ k ∧ l = k+1}
    let r : ℝ := ((t.convergent 1).den : ℝ) / (t.convergent 2).den
    let s : ℝ := (((1-t).convergent 1).den : ℝ) / ((1-t).convergent 2).den
    have hr : 0 < r := par_ratio_pos t 1
    have hs : 0 < s := par_ratio_pos (1-t) 1
    let D' : ℝ := |D| * (1+r/s)
    have hDD : D ≤ D' := by
      dsimp [D']
      have : 0 ≤ |D| * (r/s) := mul_nonneg (abs_nonneg _) (div_pos hr hs).le
      nlinarith [le_abs_self D]
    have hDr : D*r ≤ D'*s := by
      dsimp [D']
      have hcan : (r/s)*s = r := div_mul_cancel₀ r hs.ne'
      nlinarith [le_abs_self D, abs_nonneg D, mul_nonneg (abs_nonneg D) hs.le]
    have hF : ∀ l ∈ F, ∀ j ∈ Finset.Icc 1 l,
        (((1-t).convergent l).den : ℝ) / ((1-t).convergent (l+1)).den ≤
          D' * ((((1-t).convergent j).den : ℝ) / ((1-t).convergent (j+1)).den) := by
      rintro l ⟨k, hk, hk2, rfl⟩ j hj
      rw [par_den_reflect_up t ht0 hlt k (by omega),
        par_den_reflect_up t ht0 hlt (k+1) (by omega)]
      by_cases hj1 : j = 1
      · subst j
        exact (hE k hk 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hDr
      · have hj2 : 2 ≤ j := by have := Finset.mem_Icc.mp hj; omega
        have hj' : j-1 ∈ Finset.Icc 1 k := by
          have := Finset.mem_Icc.mp hj
          simp only [Finset.mem_Icc]
          omega
        have hdj := par_den_reflect_up t ht0 hlt (j-1) (by omega)
        have hdj1 := par_den_reflect_up t ht0 hlt j (by omega)
        rw [show j-1+1 = j by omega] at hdj
        rw [hdj, hdj1]
        have hh := hE k hk (j-1) hj'
        rw [show j-1+1 = j by omega] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right hDD (by simpa only [show j-1+1 = j by omega] using (par_ratio_pos t (j-1)).le))
    obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hDZ (1-t) hb hb0 hb1 F D' hF δ hδ0 hδ1
    refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    intro k hk he hn x hx hsep
    have hk' := hk2 k he hn
    have hodd : Odd (k+1) := he.add_odd (by decide : Odd 1)
    have hd := par_den_reflect_up t ht0 hlt k (by omega)
    have hsep' := par_reflection_separation t x δ (t.convergent k).den
      (Rat.den_pos _) hsep
    have hh := hc (k+1) ⟨k, hk, hk', rfl⟩ hodd (by rwa [hd])
      (Int.fract (-x)) (hxmem x) (by rwa [hd])
    rw [hd, par_reflection_product] at hh
    exact hh
  · let F : Set ℕ := {l | ∃ k ∈ E, 2 ≤ k ∧ l = k-1}
    have hF : ∀ l ∈ F, ∀ j ∈ Finset.Icc 1 l,
        (((1-t).convergent l).den : ℝ) / ((1-t).convergent (l+1)).den ≤
          D * ((((1-t).convergent j).den : ℝ) / ((1-t).convergent (j+1)).den) := by
      rintro l ⟨k, hk, hk2, rfl⟩ j hj
      have hden (i : ℕ) (hi : 1 ≤ i) :
          ((1-t).convergent i).den = (t.convergent (i+1)).den := by
        have hh := par_den_reflect_down t hgt ht1 (i+1) (by omega)
        simpa using hh
      rw [hden (k-1) (by omega), hden (k-1+1) (by omega),
        hden j (by have := Finset.mem_Icc.mp hj; omega), hden (j+1) (by omega)]
      simp only [show k-1+1 = k by omega]
      apply hE k hk (j+1)
      have := Finset.mem_Icc.mp hj
      simp only [Finset.mem_Icc]
      omega
    obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hDZ (1-t) hb hb0 hb1 F D hF δ hδ0 hδ1
    refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    intro k hk he hn x hx hsep
    have hk' := hk2 k he hn
    have hodd : Odd (k-1) := by
      obtain ⟨j, hj⟩ := he
      exact ⟨j-1, by omega⟩
    have hd := par_den_reflect_down t hgt ht1 k hk'
    have hsep' := par_reflection_separation t x δ (t.convergent k).den
      (Rat.den_pos _) hsep
    have hh := hc (k-1) ⟨k, hk, hk', rfl⟩ hodd (by rwa [hd])
      (Int.fract (-x)) (hxmem x) (by rwa [hd])
    rw [hd, par_reflection_product] at hh
    exact hh


/-- DZ Proposition 2.1 for both parities and every positive irrational parameter. -/
theorem dzAll_of_dz (a : ℝ) (ha : Irrational a) (ha0 : 0 < a)
    (E : Set ℕ) (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((a.convergent k).den : ℝ) / (a.convergent (k + 1)).den ≤
        D * (((a.convergent j).den : ℝ) / (a.convergent (j + 1)).den))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, 100 < (a.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (a.convergent k).den ≤ distInt x / (a.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (a.convergent k).den,
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) * a) ∧
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) / ((a.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ≤ c₁ := by
  have ht : Irrational (Int.fract a) := ha.sub_intCast ⌊a⌋
  have ht0 : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg a)
    (Ne.symm (by simpa using ht.ne_rat 0))
  have ht1 := Int.fract_lt_one a
  have hE' : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      (((Int.fract a).convergent k).den : ℝ) /
        ((Int.fract a).convergent (k+1)).den ≤
      D * ((((Int.fract a).convergent j).den : ℝ) /
        ((Int.fract a).convergent (j+1)).den) := by
    simpa only [par_den_fract] using hE
  obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ :=
    hDZ (Int.fract a) ht ht0 ht1 E D hE' δ hδ0 hδ1
  obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ :=
    par_even_unit hDZ (Int.fract a) ht ht0 ht1 E D hE' δ hδ0 hδ1
  refine ⟨max u₁ v₁, min u₂ v₂, lt_max_of_lt_left hu₁,
    lt_min hu₂ hv₂, ?_⟩
  intro k hk hn x hx hsep
  have hsep' :
      δ / ((Int.fract a).convergent k).den ≤
        distInt x / ((Int.fract a).convergent k).den ∧
      ∀ n ∈ Finset.Icc 1 ((Int.fract a).convergent k).den,
        δ / ((Int.fract a).convergent k).den ≤ distInt (x - (n : ℝ) * Int.fract a) ∧
        δ / ((Int.fract a).convergent k).den ≤
          distInt (x - (n : ℝ) / (((Int.fract a).convergent k).den : ℝ)) := by
    simpa only [par_den_fract, par_distInt_mul_fract] using hsep
  have hn' : 100 < ((Int.fract a).convergent k).den := by
    rwa [par_den_fract]
  rcases Nat.even_or_odd k with he | ho
  · have hh := hv k hk he hn' x hx hsep'
    simp only [par_den_fract, par_e_mul_fract] at hh
    exact ⟨(min_le_right _ _).trans hh.1, hh.2.trans (le_max_right _ _)⟩
  · have hh := hu k hk ho hn' x hx hsep'
    simp only [par_den_fract, par_e_mul_fract] at hh
    exact ⟨(min_le_left _ _).trans hh.1, hh.2.trans (le_max_left _ _)⟩

end DZ
end HRTSym
end
end
