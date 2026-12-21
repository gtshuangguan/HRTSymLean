module

public import Mathlib
public import HRTSym.Infra.DZ.Analytic

public section
noncomputable section
namespace HRTSym

/-- An integer window about an arbitrary real center has uniformly bounded
cardinality. The extra endpoint avoids any integral-center convention. -/
lemma dz_integer_window_card (s : Finset ℤ) (y : ℝ) (B : ℕ)
    (hs : ∀ j ∈ s, |y - j| ≤ B) : s.card ≤ 2 * B + 2 := by
  have hsub : s ⊆ Finset.Icc (⌊y⌋ - (B : ℤ)) (⌊y⌋ + B + 1) := by
    intro j hj
    obtain ⟨hl, hu⟩ := abs_le.mp (hs j hj)
    have hf := Int.floor_le y
    have hg := Int.lt_floor_add_one y
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊y⌋ : ℝ) - B ≤ j by linarith)
    · exact_mod_cast (show (j : ℝ) ≤ (⌊y⌋ : ℝ) + B + 1 by linarith)
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have he : (⌊y⌋ + (B : ℤ) + 1 + 1 - (⌊y⌋ - B)).toNat = 2 * B + 2 := by
    omega
  rwa [he] at hc

/-- The corresponding bound for natural indices, used for the near factors. -/
lemma dz_natural_window_card (s : Finset ℕ) (y : ℝ) (B : ℕ)
    (hs : ∀ j ∈ s, |y - j| ≤ B) : s.card ≤ 2 * B + 2 := by
  let t := s.image (fun j : ℕ => (j : ℤ))
  have ht : t.card = s.card := Finset.card_image_of_injective _ Int.ofNat_injective
  rw [← ht]
  apply dz_integer_window_card t y B
  intro j hj
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
  simpa using hs n hn

/-- Two separated nearby phases have comparable chord lengths. All constants
are independent of the denominator. Integer translates of the phases may be
chosen before applying this estimate. -/
theorem dz_near_factor_ratio (x a b δ N B : ℝ)
    (hδ : 0 < δ) (hN : 0 < N) (hB : 0 < B)
    (ha : δ / N ≤ distInt (x - a))
    (hb : δ / N ≤ distInt (x - b))
    (hnear : |x - b| ≤ B / N) (hshift : |a - b| ≤ 1 / N) :
    (4 * δ) / (2 * Real.pi * B) ≤ ‖e x - e a‖ / ‖e x - e b‖ ∧
      ‖e x - e a‖ / ‖e x - e b‖ ≤
        (2 * Real.pi * (B + 1)) / (4 * δ) := by
  have hδN : 0 < δ / N := div_pos hδ hN
  have hbl : 4 * δ / N ≤ ‖e x - e b‖ := by
    have := dz_chord_lower x b
    calc
      _ = 4 * (δ / N) := by ring
      _ ≤ 4 * distInt (x - b) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ _ := this
  have hal : 4 * δ / N ≤ ‖e x - e a‖ := by
    have := dz_chord_lower x a
    calc
      _ = 4 * (δ / N) := by ring
      _ ≤ 4 * distInt (x - a) := mul_le_mul_of_nonneg_left ha (by norm_num)
      _ ≤ _ := this
  have hbu : ‖e x - e b‖ ≤ (2 * Real.pi * B) / N := by
    have := dz_chord_upper_linear x b
    have hm := mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2 * Real.pi by positivity)
    calc
      _ ≤ 2 * Real.pi * |x - b| := this
      _ ≤ 2 * Real.pi * (B / N) := hm
      _ = _ := by ring
  have hau : ‖e x - e a‖ ≤ (2 * Real.pi * (B + 1)) / N := by
    have ht : |x - a| ≤ (B + 1) / N := by
      have ht : |x - a| ≤ |x - b| + |a - b| := by
        simpa only [sub_sub_sub_cancel_right] using abs_sub (x - b) (a - b)
      calc
        _ ≤ |x - b| + |a - b| := ht
        _ ≤ B / N + 1 / N := add_le_add hnear hshift
        _ = _ := by ring
    calc
      _ ≤ 2 * Real.pi * |x - a| := dz_chord_upper_linear x a
      _ ≤ 2 * Real.pi * ((B + 1) / N) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hbpos : 0 < ‖e x - e b‖ := lt_of_lt_of_le (by positivity) hbl
  constructor
  · calc
      _ = (4 * δ / N) / ((2 * Real.pi * B) / N) := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity) hal hbpos hbu
  · calc
      _ ≤ ((2 * Real.pi * (B + 1)) / N) / (4 * δ / N) :=
        div_le_div₀ (by positivity) hau (by positivity) hbl
      _ = _ := by field_simp

/-- Uniform product comparison for any bounded collection of near phases.
Taking the minimum and maximum with one makes this valid also for an empty
collection and avoids requiring a fixed number of near indices. -/
theorem dz_near_product_ratio {ι : Type*} (s : Finset ι) (K : ℕ)
    (x : ℝ) (a b : ι → ℝ) (δ N B : ℝ)
    (hδ : 0 < δ) (hN : 0 < N) (hB : 0 < B) (hcard : s.card ≤ K)
    (ha : ∀ i ∈ s, δ / N ≤ distInt (x - a i))
    (hb : ∀ i ∈ s, δ / N ≤ distInt (x - b i))
    (hnear : ∀ i ∈ s, |x - b i| ≤ B / N)
    (hshift : ∀ i ∈ s, |a i - b i| ≤ 1 / N) :
    (min 1 ((4 * δ) / (2 * Real.pi * B))) ^ K ≤
      ∏ i ∈ s, ‖e x - e (a i)‖ / ‖e x - e (b i)‖ ∧
    (∏ i ∈ s, ‖e x - e (a i)‖ / ‖e x - e (b i)‖) ≤
      (max 1 ((2 * Real.pi * (B + 1)) / (4 * δ))) ^ K := by
  have hf (i) (hi : i ∈ s) :=
    dz_near_factor_ratio x (a i) (b i) δ N B hδ hN hB
      (ha i hi) (hb i hi) (hnear i hi) (hshift i hi)
  have hl : 0 ≤ min 1 ((4 * δ) / (2 * Real.pi * B)) := by positivity
  constructor
  · calc
      _ ≤ (min 1 ((4 * δ) / (2 * Real.pi * B))) ^ s.card :=
        pow_le_pow_of_le_one hl (min_le_left _ _) hcard
      _ = ∏ _i ∈ s, min 1 ((4 * δ) / (2 * Real.pi * B)) :=
        (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hl)
        (fun i hi => (min_le_right _ _).trans (hf i hi).1)
  · calc
      _ ≤ ∏ _i ∈ s, max 1 ((2 * Real.pi * (B + 1)) / (4 * δ)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i hi => (hf i hi).2.trans (le_max_right _ _))
      _ = (max 1 ((2 * Real.pi * (B + 1)) / (4 * δ))) ^ s.card :=
        Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hcard

/-- Near-factor comparison on the rational grid, with the cardinality bound
derived from the grid window rather than supplied as a premise. -/
theorem dz_near_grid_product (s : Finset ℕ) (x δ : ℝ) (N B : ℕ)
    (a : ℕ → ℝ) (hδ : 0 < δ) (hN : 0 < N) (hB : 0 < B)
    (ha : ∀ n ∈ s, δ / N ≤ distInt (x - a n))
    (hb : ∀ n ∈ s, δ / N ≤ distInt (x - (n : ℝ) / N))
    (hnear : ∀ n ∈ s, |x - (n : ℝ) / N| ≤ (B : ℝ) / N)
    (hshift : ∀ n ∈ s, |a n - (n : ℝ) / N| ≤ 1 / (N : ℝ)) :
    (min 1 ((4 * δ) / (2 * Real.pi * B))) ^ (2 * B + 2) ≤
      ∏ n ∈ s, ‖e x - e (a n)‖ / ‖e x - e ((n : ℝ) / N)‖ ∧
    (∏ n ∈ s, ‖e x - e (a n)‖ / ‖e x - e ((n : ℝ) / N)‖) ≤
      (max 1 ((2 * Real.pi * (B + 1)) / (4 * δ))) ^ (2 * B + 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hcard : s.card ≤ 2 * B + 2 := by
    apply dz_natural_window_card s ((N : ℝ) * x) B
    intro n hn
    have he : |(N : ℝ) * x - n| = N * |x - (n : ℝ) / N| := by
      have ht : (N : ℝ) * x - n = N * (x - (n : ℝ) / N) := by field_simp
      rw [ht, abs_mul, abs_of_pos hNr]
    rw [he]
    have ht := mul_le_mul_of_nonneg_left (hnear n hn) hNr.le
    simpa only [mul_div_cancel₀ _ (ne_of_gt hNr)] using ht
  exact dz_near_product_ratio s (2 * B + 2) x a (fun n => (n : ℝ) / N)
    δ N B hδ hNr hBr hcard ha hb hnear hshift

end HRTSym
end
end
