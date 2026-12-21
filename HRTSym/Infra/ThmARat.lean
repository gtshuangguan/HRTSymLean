module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.ExpPoly
public import HRTSym.Infra.DecaySet
public import HRTSym.Infra.Orbit
public import HRTSym.Infra.Selection
public import HRTSym.Infra.ContFrac
import all HRTSym.Infra.ContFrac
import all HRTSym.Infra.ExpPoly
import all HRTSym.Infra.ThmANormalize
public import HRTSym.Frozen.Lemma41
public import HRTSym.Infra.ThmANormalize

/-!
# Theorem A without a Diophantine estimate on the pair (α, v) irrational

Frame: decay set + orbit identity; producers of a fixed positive lower bound.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- The product of ratios appearing in the orbit identity. -/
def ta2LB (Pn Qn : ℝ → ℝ) (t₀ : ℝ) (N : ℕ) : ℝ :=
  ((∏ j ∈ Finset.range (N + 1), Qn (t₀ + (j : ℝ))) /
      (∏ j ∈ Finset.range (N + 1), Pn (t₀ + (j : ℝ)))) *
    ((∏ j ∈ Finset.range N, Pn (t₀ - 1 - (j : ℝ))) /
      (∏ j ∈ Finset.range N, Qn (t₀ - 1 - (j : ℝ))))

theorem ta2_orbit_identity (G Pn Qn : ℝ → ℝ) (t₀ : ℝ)
    (hrec : ∀ n : ℤ, Pn (t₀ + n) * G (t₀ + n) = Qn (t₀ + n) * G (t₀ + n - 1))
    (hP : ∀ n : ℤ, Pn (t₀ + n) ≠ 0) (hQ : ∀ n : ℤ, Qn (t₀ + n) ≠ 0) (N : ℕ) :
    G (t₀ + (N : ℝ)) * G (t₀ - (N : ℝ) - 1) = G (t₀ - 1) ^ 2 * ta2LB Pn Qn t₀ N := by
  rw [w6_orbit_forward G Pn Qn t₀ hrec hP N, w6_orbit_backward G Pn Qn t₀ hrec hQ N]
  unfold ta2LB
  ring

theorem ta2_frame (g P Q : ℝ → ℂ) (hg : MemLp g 2 volume) (hg0 : ¬ (g =ᵐ[volume] 0))
    (hP : volume {t | P t = 0} = 0) (hQ : volume {t | Q t = 0} = 0)
    (hrel : ∀ᵐ t ∂volume, g t * P t = g (t - 1) * Q t)
    (hprod : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Icc 0 1 → 0 < volume S →
      (∀ t ∈ S, ∀ n : ℤ, 0 < ‖P (t + n)‖ ∧ 0 < ‖Q (t + n)‖) →
      ∃ t₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        δ ≤ ta2LB (fun t => ‖P t‖) (fun t => ‖Q t‖) t₀ N) : False := by
  obtain ⟨S, hS1, hSm, hSpos, hSrel, hSdec⟩ := decaySet_exists g P Q hg hg0 hP hQ hrel
  obtain ⟨t₀, ht₀, δ, hδ, hM⟩ := hprod S hSm hS1 hSpos
    (fun t ht n => ⟨norm_pos_iff.2 (hSrel t ht n).2.2.1, norm_pos_iff.2 (hSrel t ht n).2.2.2⟩)
  have hG1 : 0 < ‖g (t₀ - 1)‖ := by
    have := (hSrel t₀ ht₀ (-1)).2.1
    have e1 : t₀ + (((-1 : ℤ)) : ℝ) = t₀ - 1 := by push_cast; ring
    rw [e1] at this
    exact norm_pos_iff.2 this
  set ε : ℝ := ‖g (t₀ - 1)‖ * Real.sqrt δ with hε
  have hεpos : 0 < ε := mul_pos hG1 (Real.sqrt_pos.2 hδ)
  obtain ⟨M, hMdec⟩ := hSdec ε hεpos
  obtain ⟨N, hNM, hLB⟩ := hM M
  have h1 := hMdec (N : ℤ) (by simpa using hNM) t₀ ht₀
  have h2 := hMdec (-(N : ℤ) - 1) (by
    rw [abs_of_nonpos (by omega)]; omega) t₀ ht₀
  have hid := ta2_orbit_identity (fun t => ‖g t‖) (fun t => ‖P t‖) (fun t => ‖Q t‖) t₀
    (fun n => by
      have := (hSrel t₀ ht₀ n).1
      have := congrArg norm this
      simp only [norm_mul] at this
      linarith [this, mul_comm ‖P (t₀ + n)‖ ‖g (t₀ + n)‖])
    (fun n => (norm_pos_iff.2 (hSrel t₀ ht₀ n).2.2.1).ne')
    (fun n => (norm_pos_iff.2 (hSrel t₀ ht₀ n).2.2.2).ne') N
  have e2 : t₀ + (((-(N : ℤ) - 1 : ℤ)) : ℝ) = t₀ - (N : ℝ) - 1 := by push_cast; ring
  rw [e2] at h2
  have e3 : t₀ + (((N : ℤ)) : ℝ) = t₀ + (N : ℝ) := by push_cast; ring
  rw [e3] at h1
  have hlt : ‖g (t₀ + (N : ℝ))‖ * ‖g (t₀ - (N : ℝ) - 1)‖ < ε * ε :=
    mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hεε : ε * ε = ‖g (t₀ - 1)‖ ^ 2 * δ := by
    rw [hε]
    have := Real.mul_self_sqrt hδ.le
    calc ‖g (t₀ - 1)‖ * Real.sqrt δ * (‖g (t₀ - 1)‖ * Real.sqrt δ)
        = ‖g (t₀ - 1)‖ ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by ring
      _ = _ := by rw [this]
  have : ‖g (t₀ - 1)‖ ^ 2 * δ ≤ ‖g (t₀ - 1)‖ ^ 2 * ta2LB (fun t => ‖P t‖) (fun t => ‖Q t‖) t₀ N :=
    mul_le_mul_of_nonneg_left hLB (by positivity)
  linarith

theorem ta2_LB_swap (Pn Qn : ℝ → ℝ) (t₀ : ℝ) (N : ℕ) :
    ta2LB Pn Qn t₀ N =
      ((∏ j ∈ Finset.range (N + 1), Qn (t₀ + (j : ℝ))) /
        (∏ j ∈ Finset.range N, Qn (t₀ - 1 - (j : ℝ)))) *
      ((∏ j ∈ Finset.range N, Pn (t₀ - 1 - (j : ℝ))) /
        (∏ j ∈ Finset.range (N + 1), Pn (t₀ + (j : ℝ)))) := by
  unfold ta2LB
  ring

theorem ta2_prodA (Pn Qn : ℝ → ℝ) (q : ℕ) (hq : 0 < q)
    (hPp : ∀ x, Pn (x + q) = Pn x) (hQp : ∀ x, Qn (x + q) = Qn x)
    (S : Set ℝ) (hSpos : 0 < volume S)
    (hpos : ∀ t ∈ S, ∀ n : ℤ, 0 < Pn (t + n) ∧ 0 < Qn (t + n)) :
    ∃ t₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ δ ≤ ta2LB Pn Qn t₀ N := by
  obtain ⟨t₀, ht₀⟩ := nonempty_of_measure_ne_zero hSpos.ne'
  have h0 := hpos t₀ ht₀ 0
  simp only [Int.cast_zero, add_zero] at h0
  refine ⟨t₀, ht₀, Qn t₀ / Pn t₀, div_pos h0.2 h0.1, fun M => ⟨M * q, ?_, ?_⟩⟩
  · exact Nat.le_mul_of_pos_right M hq
  · have hP := (w6_periodic_block_cancellation Pn t₀ q hq
      (fun j => hPp _) (fun j => (hpos t₀ ht₀ j).1) M 0 hq).2
    have hQ := (w6_periodic_block_cancellation Qn t₀ q hq
      (fun j => hQp _) (fun j => (hpos t₀ ht₀ j).2) M 0 hq).1
    rw [ta2_LB_swap]
    simp only [add_zero, Finset.prod_range_zero, Nat.cast_zero] at hP hQ ⊢
    rw [hP, hQ]
    simp [div_eq_mul_inv, mul_comm]

/-- The Laurent polynomial `∑_{j=-n}^n c_j e(j a t)` of Lemma 4.1. -/
def ta2Poly (a : ℝ) (n : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e ((j : ℝ) * a * t)

theorem ta2_prod_Icc_pos (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (1 : ℤ) N, f m = ∏ j ∈ Finset.range N, f ((j : ℤ) + 1) := by
  refine Finset.prod_nbij' (fun m : ℤ => (m - 1).toNat) (fun j : ℕ => (j : ℤ) + 1)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro j hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

theorem ta2_prod_Icc_neg (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), f m = ∏ j ∈ Finset.range N, f (-1 - (j : ℤ)) := by
  refine Finset.prod_nbij' (fun m : ℤ => (-1 - m).toNat) (fun j : ℕ => -1 - (j : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro j hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

theorem ta2_l41_select (a : ℝ) (ha : 0 < a) (hirr : Irrational a) (n : ℕ) (hn : 1 ≤ n)
    (c : ℤ → ℂ) (hP : ∃ t : ℝ, ta2Poly a n c t ≠ 0)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS1 : S ⊆ Set.Icc 0 1) (hSpos : 0 < volume S)
    (q : ℕ) (hq : 0 < q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ t ∈ S, ∃ r < q, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ m % q = r ∧
      C₂ ≤ (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t - 1 - (j : ℝ))‖) /
            (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t + ((j : ℝ) + 1))‖) ∧
      (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t - 1 - (j : ℝ))‖) /
            (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t + ((j : ℝ) + 1))‖) ≤ C₁ := by
  classical
  obtain ⟨E, D, hEinf, hE⟩ := exists_infinite_E a hirr
  have hvolI : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp
  have hsfin : volume S ≠ ⊤ := ne_top_of_le_ne_top (by rw [hvolI]; exact ENNReal.one_ne_top)
    (measure_mono hS1)
  set s : ℝ := (volume S).toReal with hs
  have hspos : 0 < s := ENNReal.toReal_pos hSpos.ne' hsfin
  set ε : ℝ := min (1 / 4) (s / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεs : ε ≤ s / 2 := min_le_right _ _
  obtain ⟨C₁, C₂, hC₁, hC₂, hL⟩ := HRTSym.lemma41 a ha hirr n hn c hP E D hE ε hε0 hε1
  choose! A hA1 hA2 hA3 hA4 using hL
  let I : Set ℕ := {k | k ∈ E ∧ 100 < N a k}
  have hev : ∀ᶠ k in atTop, (101 : ℝ) ≤ N a k :=
    (w3_N_tendsto_atTop hirr).eventually_ge_atTop 101
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hI : I.Infinite := by
    have h1 : (E \ Set.Iio K).Infinite := hEinf.sdiff (Set.finite_Iio K)
    refine h1.mono ?_
    intro k hk
    refine ⟨hk.1, ?_⟩
    have := hK k (not_lt.1 hk.2)
    exact_mod_cast (by linarith : (100 : ℝ) < N a k)
  let A' : ℕ → Set ℝ := fun k => if k ∈ I then A k else ∅
  have hA'm : ∀ k, MeasurableSet (A' k) := by
    intro k
    by_cases hk : k ∈ I
    · simp only [A', hk, ite_true]; exact hA2 k hk.1 hk.2
    · simp only [A', hk, ite_false]; exact MeasurableSet.empty
  have hmeasure : ∀ k ∈ I, ENNReal.ofReal (s / 2) ≤ volume (S ∩ A' k) := by
    intro k hk
    have hAk : A' k = A k := by simp only [A', hk, ite_true]
    rw [hAk]
    have hsub := hA1 k hk.1 hk.2
    have hAm := hA2 k hk.1 hk.2
    have hAv := hA3 k hk.1 hk.2
    have hAfin : volume (A k) ≠ ⊤ := ne_top_of_le_ne_top (by rw [hvolI]; exact ENNReal.one_ne_top)
      (measure_mono hsub)
    have hUfin : volume (S ∪ A k) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvolI]; exact ENNReal.one_ne_top)
        (measure_mono (Set.union_subset hS1 hsub))
    have hUle : volume (S ∪ A k) ≤ 1 := by
      calc volume (S ∪ A k) ≤ volume (Set.Icc (0 : ℝ) 1) :=
            measure_mono (Set.union_subset hS1 hsub)
        _ = 1 := hvolI
    have hIfin : volume (S ∩ A k) ≠ ⊤ :=
      ne_top_of_le_ne_top hsfin (measure_mono Set.inter_subset_left)
    have hid := measure_union_add_inter (μ := volume) S hAm
    have hid' := congrArg ENNReal.toReal hid
    rw [ENNReal.toReal_add hUfin hIfin, ENNReal.toReal_add hsfin hAfin] at hid'
    have hUr : (volume (S ∪ A k)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hUle
      simpa using this
    have hAr : 1 - ε ≤ (volume (A k)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hAfin).1 hAv
    apply ENNReal.ofReal_le_of_le_toReal
    rw [← hs] at hid'
    linarith
  obtain ⟨t, htS, r, hr, hinf⟩ := w6_reverse_fatou_residue_selection S A' I (fun k => N a k) q hq
    (ENNReal.ofReal (s / 2)) hSm hsfin hA'm hI (ENNReal.ofReal_pos.2 (by positivity)) hmeasure
  refine ⟨C₁, C₂, hC₁, hC₂, t, htS, r, hr, fun M => ?_⟩
  have hev2 : ∀ᶠ k in atTop, (M : ℝ) ≤ N a k :=
    (w3_N_tendsto_atTop hirr).eventually_ge_atTop (M : ℝ)
  obtain ⟨K', hK'⟩ := eventually_atTop.1 hev2
  have hne : (({n | n ∈ I ∧ t ∈ A' n ∧ N a n % q = r}) \ Set.Iio K').Nonempty :=
    (hinf.sdiff (Set.finite_Iio K')).nonempty
  obtain ⟨k, ⟨hkI, htk, hkr⟩, hkK⟩ := hne
  have hAk : A' k = A k := by simp only [A', hkI, ite_true]
  rw [hAk] at htk
  have hM : M ≤ N a k := by exact_mod_cast hK' k (not_lt.1 hkK)
  refine ⟨N a k, hM, hkr, ?_⟩
  have hb := hA4 k hkI.1 hkI.2 t htk t htk
  rw [ta2_prod_Icc_neg (fun m => ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e ((j : ℝ) * a * (t + (m : ℝ)))‖),
    ta2_prod_Icc_pos (fun m => ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e ((j : ℝ) * a * (t + (m : ℝ)))‖)] at hb
  have e1 : ∀ j : ℕ, t + (((-1 - (j : ℤ) : ℤ)) : ℝ) = t - 1 - (j : ℝ) := by
    intro j; push_cast; ring
  have e2 : ∀ j : ℕ, t + ((((j : ℤ) + 1 : ℤ)) : ℝ) = t + ((j : ℝ) + 1) := by
    intro j; push_cast; ring
  simp only [e1, e2] at hb
  exact hb

theorem ta2_prodQ41 (Pn Qn : ℝ → ℝ) (q : ℕ) (hq : 0 < q)
    (hPp : ∀ x, Pn (x + q) = Pn x)
    (a : ℝ) (ha : 0 < a) (hirr : Irrational a) (n : ℕ) (hn : 1 ≤ n) (c : ℤ → ℂ)
    (hP : ∃ t : ℝ, ta2Poly a n c t ≠ 0) (hQn : ∀ t, Qn t = ‖ta2Poly a n c t‖)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS1 : S ⊆ Set.Icc 0 1) (hSpos : 0 < volume S)
    (hpos : ∀ t ∈ S, ∀ n : ℤ, 0 < Pn (t + n) ∧ 0 < Qn (t + n)) :
    ∃ t₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ δ ≤ ta2LB Pn Qn t₀ N := by
  obtain ⟨C₁, C₂, hC₁, hC₂, t, htS, r, hr, hsel⟩ :=
    ta2_l41_select a ha hirr n hn c hP S hSm hS1 hSpos q hq
  have hPpos : ∀ j : ℤ, 0 < Pn (t + (j : ℝ)) := fun j => (hpos t htS j).1
  have hQpos : ∀ j : ℤ, 0 < Qn (t + (j : ℝ)) := fun j => (hpos t htS j).2
  have h0 : 0 < Qn t := by simpa using hQpos 0
  set Dr : ℝ := (∏ j ∈ Finset.range r, Pn (t - 1 - (j : ℝ))) /
      (∏ j ∈ Finset.range (r + 1), Pn (t + (j : ℝ))) with hDr
  have hDrpos : 0 < Dr := by
    apply div_pos
    · apply Finset.prod_pos; intro j _
      have := hPpos (-1 - (j : ℤ)); convert this using 2; push_cast; ring
    · apply Finset.prod_pos; intro j _
      have := hPpos (j : ℤ); simpa using this
  refine ⟨t, htS, Qn t / C₁ * Dr, mul_pos (div_pos h0 hC₁) hDrpos, fun M => ?_⟩
  obtain ⟨m, hm, hmr, hlo, hhi⟩ := hsel M
  refine ⟨m, hm, ?_⟩
  have hblock := (w6_periodic_block_cancellation Pn t q hq (fun j => hPp _) hPpos
    (m / q) r hr).2
  have hmdecomp : m / q * q + r = m := by
    have := Nat.div_add_mod m q
    rw [hmr] at this; rw [mul_comm]; exact this
  rw [hmdecomp] at hblock
  rw [ta2_LB_swap]
  have hfwd : ∏ j ∈ Finset.range (m + 1), Qn (t + (j : ℝ)) =
      (∏ j ∈ Finset.range m, Qn (t + ((j : ℝ) + 1))) * Qn t := by
    rw [Finset.prod_range_succ']
    simp
  set A' : ℝ := ∏ j ∈ Finset.range m, Qn (t + ((j : ℝ) + 1)) with hA'
  set B' : ℝ := ∏ j ∈ Finset.range m, Qn (t - 1 - (j : ℝ)) with hB'
  have hA'pos : 0 < A' := by
    apply Finset.prod_pos; intro j _
    have := hQpos ((j : ℤ) + 1); convert this using 2; push_cast; ring
  have hB'pos : 0 < B' := by
    apply Finset.prod_pos; intro j _
    have := hQpos (-1 - (j : ℤ)); convert this using 2; push_cast; ring
  have hratio : B' / A' = (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t - 1 - (j : ℝ))‖) /
      (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t + ((j : ℝ) + 1))‖) := by
    simp only [hB', hA', hQn]
  have hle : B' / A' ≤ C₁ := by rw [hratio]; exact hhi
  have h1 : 1 / C₁ ≤ A' / B' := by
    have := one_div_le_one_div_of_le (div_pos hB'pos hA'pos) hle
    rwa [one_div_div] at this
  rw [hfwd, hblock]
  have h2 : Qn t / C₁ ≤ (A' * Qn t) / B' := by
    calc Qn t / C₁ = Qn t * (1 / C₁) := by ring
      _ ≤ Qn t * (A' / B') := mul_le_mul_of_nonneg_left h1 h0.le
      _ = (A' * Qn t) / B' := by ring
  exact mul_le_mul_of_nonneg_right h2 hDrpos.le

theorem ta2_prodP41 (Pn Qn : ℝ → ℝ) (κ : ℝ) (hκ : 0 < κ) (hQc : ∀ t, Qn t = κ)
    (a : ℝ) (ha : 0 < a) (hirr : Irrational a) (n : ℕ) (hn : 1 ≤ n) (c : ℤ → ℂ)
    (hP : ∃ t : ℝ, ta2Poly a n c t ≠ 0) (hPn : ∀ t, Pn t = ‖ta2Poly a n c t‖)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS1 : S ⊆ Set.Icc 0 1) (hSpos : 0 < volume S)
    (hpos : ∀ t ∈ S, ∀ n : ℤ, 0 < Pn (t + n) ∧ 0 < Qn (t + n)) :
    ∃ t₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ δ ≤ ta2LB Pn Qn t₀ N := by
  obtain ⟨C₁, C₂, hC₁, hC₂, t, htS, r, hr, hsel⟩ :=
    ta2_l41_select a ha hirr n hn c hP S hSm hS1 hSpos 1 Nat.one_pos
  have hPpos : ∀ j : ℤ, 0 < Pn (t + (j : ℝ)) := fun j => (hpos t htS j).1
  have h0 : 0 < Pn t := by simpa using hPpos 0
  refine ⟨t, htS, κ * C₂ / Pn t, div_pos (mul_pos hκ hC₂) h0, fun M => ?_⟩
  obtain ⟨m, hm, -, hlo, -⟩ := hsel M
  refine ⟨m, hm, ?_⟩
  set A' : ℝ := ∏ j ∈ Finset.range m, Pn (t + ((j : ℝ) + 1)) with hA'
  set B' : ℝ := ∏ j ∈ Finset.range m, Pn (t - 1 - (j : ℝ)) with hB'
  have hA'pos : 0 < A' := by
    apply Finset.prod_pos; intro j _
    have := hPpos ((j : ℤ) + 1); convert this using 2; push_cast; ring
  have hratio : B' / A' = (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t - 1 - (j : ℝ))‖) /
      (∏ j ∈ Finset.range m, ‖ta2Poly a n c (t + ((j : ℝ) + 1))‖) := by
    simp only [hB', hA', hPn]
  have hfwd : ∏ j ∈ Finset.range (m + 1), Pn (t + (j : ℝ)) = A' * Pn t := by
    rw [Finset.prod_range_succ']
    simp [hA']
  have hlo' : C₂ ≤ B' / A' := by rw [hratio]; exact hlo
  unfold ta2LB
  simp only [hQc, Finset.prod_const, Finset.card_range]
  rw [hfwd]
  have hκm : κ ^ m ≠ 0 := (pow_pos hκ m).ne'
  have heq : κ ^ (m + 1) / (A' * Pn t) * (B' / κ ^ m) = κ * (B' / A') / Pn t := by
    field_simp
    ring
  rw [heq]
  calc κ * C₂ / Pn t ≤ κ * (B' / A') / Pn t := by
        apply div_le_div_of_nonneg_right _ h0.le
        exact mul_le_mul_of_nonneg_left hlo' hκ.le
    _ = _ := rfl

theorem ta2_e_add_int (x : ℝ) (m : ℤ) : e (x + (m : ℝ)) = e x := by
  unfold e
  have : (2 * (Real.pi : ℂ) * Complex.I * (((x + (m : ℝ) : ℝ)) : ℂ)) =
      2 * Real.pi * Complex.I * (x : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ta2_trig_nonzero (α : ℝ) (hα : 0 < α) (F : Finset ℤ) (c : ℤ → ℂ)
    (hc : ∃ k ∈ F, c k ≠ 0) :
    (∃ t : ℝ, (∑ k ∈ F, c k * e ((k : ℝ) * α * t)) ≠ 0) ∧
    volume {t : ℝ | (∑ k ∈ F, c k * e ((k : ℝ) * α * t)) = 0} = 0 := by
  classical
  have hinj : Function.Injective (fun k : ℤ => (k : ℝ) * α) := by
    intro k k' h
    have := mul_right_cancel₀ hα.ne' h
    exact_mod_cast this
  let s : Finset ℝ := F.image (fun k : ℤ => (k : ℝ) * α)
  let c' : ℝ → ℂ := fun ν => ∑ k ∈ F, if (k : ℝ) * α = ν then c k else 0
  have hc' : ∀ k ∈ F, c' ((k : ℝ) * α) = c k := by
    intro k hk
    simp only [c']
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have : (k' : ℝ) * α ≠ (k : ℝ) * α := fun h => hk' (hinj h)
      simp [this]
    · intro h; exact absurd hk h
  have hexp : ∀ t, expPoly s c' t = ∑ k ∈ F, c k * e ((k : ℝ) * α * t) := by
    intro t
    unfold expPoly
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hc' k hk]
  obtain ⟨k₀, hk₀, hck₀⟩ := hc
  have hne := expPoly_ne_zero_of_coeff s c' ((k₀ : ℝ) * α)
    (Finset.mem_image_of_mem _ hk₀) (by rw [hc' k₀ hk₀]; exact hck₀)
  obtain ⟨t, ht⟩ := hne
  refine ⟨⟨t, by rw [← hexp]; exact ht⟩, ?_⟩
  have := expPoly_zero_set_measure_zero s c' ⟨t, ht⟩
  simpa only [hexp] using this

theorem ta2_Q_nonzero (v : ℝ) (hv : 0 < v) (d₁ d₂ : ℂ) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    (∃ t : ℝ, d₁ * e (v * t) + d₂ * e (-(v * t)) ≠ 0) ∧
    volume {t : ℝ | d₁ * e (v * t) + d₂ * e (-(v * t)) = 0} = 0 := by
  classical
  let s : Finset ℝ := {v, -v}
  let c' : ℝ → ℂ := fun ν => if ν = v then d₁ else d₂
  have hvne : v ≠ -v := by intro h; linarith
  have hexp : ∀ t, expPoly s c' t = d₁ * e (v * t) + d₂ * e (-(v * t)) := by
    intro t
    unfold expPoly
    rw [Finset.sum_pair hvne]
    have h1 : c' v = d₁ := by simp [c']
    have h2 : c' (-v) = d₂ := by simp [c', hvne.symm]
    rw [h1, h2, neg_mul]
  have hne : ∃ t, expPoly s c' t ≠ 0 := by
    rcases hd with h | h
    · exact expPoly_ne_zero_of_coeff s c' v (by simp [s]) (by simpa [c'] using h)
    · exact expPoly_ne_zero_of_coeff s c' (-v) (by simp [s])
        (by simpa [c', hvne.symm] using h)
  obtain ⟨t, ht⟩ := hne
  refine ⟨⟨t, by rw [← hexp]; exact ht⟩, ?_⟩
  have := expPoly_zero_set_measure_zero s c' ⟨t, ht⟩
  simpa only [hexp] using this

theorem ta2_period_mul (F : ℝ → ℝ) (m : ℕ) (h : ∀ x, F (x + (m : ℝ)) = F x) (k : ℕ) :
    ∀ x, F (x + ((k * m : ℕ) : ℝ)) = F x := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have : x + (((k + 1) * m : ℕ) : ℝ) = (x + (m : ℝ)) + ((k * m : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, ih, h]

theorem ta2_period_P_rat (α : ℝ) (r : ℚ) (hr : α = (r : ℝ)) (F : Finset ℤ) (c : ℤ → ℂ) (β : ℝ) :
    ∀ x, ‖e (-(β * α * (x + (r.den : ℝ)))) * ∑ k ∈ F, c k * e ((k : ℝ) * α * (x + (r.den : ℝ)))‖ =
      ‖e (-(β * α * x)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * x)‖ := by
  intro x
  have hαd : α * (r.den : ℝ) = (r.num : ℝ) := by
    rw [hr]
    have := Rat.mul_den_eq_num r
    exact_mod_cast this
  rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have : (k : ℝ) * α * (x + (r.den : ℝ)) = (k : ℝ) * α * x + ((k * r.num : ℤ) : ℝ) := by
    push_cast
    rw [← hαd]; ring
  rw [this, ta2_e_add_int]

theorem ta2_period_Q_rat (v : ℝ) (r : ℚ) (hr : v = (r : ℝ)) (d₁ d₂ : ℂ) :
    ∀ x, ‖d₁ * e (v * (x + (r.den : ℝ))) + d₂ * e (-(v * (x + (r.den : ℝ))))‖ =
      ‖d₁ * e (v * x) + d₂ * e (-(v * x))‖ := by
  intro x
  have hαd : v * (r.den : ℝ) = (r.num : ℝ) := by
    rw [hr]
    have := Rat.mul_den_eq_num r
    exact_mod_cast this
  have h1 : v * (x + (r.den : ℝ)) = v * x + ((r.num : ℤ) : ℝ) := by rw [mul_add, hαd]
  have h2 : -(v * (x + (r.den : ℝ))) = -(v * x) + (((-r.num : ℤ)) : ℝ) := by
    rw [h1]; push_cast; ring
  rw [h2, h1, ta2_e_add_int, ta2_e_add_int]

theorem ta2_e_ne_zero (x : ℝ) : e x ≠ 0 := by
  intro h
  have := norm_e x
  rw [h] at this
  simp at this

theorem ta2_P_null (α : ℝ) (hα : 0 < α) (F : Finset ℤ) (c : ℤ → ℂ) (β : ℝ)
    (hc : ∃ k ∈ F, c k ≠ 0) :
    volume {t : ℝ | e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t) = 0} = 0 := by
  have := (ta2_trig_nonzero α hα F c hc).2
  convert this using 2
  ext t
  simp [ta2_e_ne_zero]

theorem ta2_normP (α : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) (β t : ℝ) :
    ‖e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖ =
      ‖∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖ := by
  rw [norm_mul, norm_e, one_mul]

theorem ta2_Q_const (v : ℝ) (d₁ d₂ : ℂ) (hz : d₁ = 0 ∨ d₂ = 0) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖ = κ := by
  rcases hz with h | h
  · have hd2 : d₂ ≠ 0 := by
      rcases hd with h' | h'
      · exact absurd h h'
      · exact h'
    refine ⟨‖d₂‖, norm_pos_iff.2 hd2, fun t => ?_⟩
    simp [h, norm_e]
  · have hd1 : d₁ ≠ 0 := by
      rcases hd with h' | h'
      · exact h'
      · exact absurd h h'
    refine ⟨‖d₁‖, norm_pos_iff.2 hd1, fun t => ?_⟩
    simp [h, norm_e]

theorem ta2_Q_as_poly (v : ℝ) (d₁ d₂ : ℂ) (t : ℝ) :
    ta2Poly v 1 (fun j => if j = 1 then d₁ else if j = -1 then d₂ else 0) t =
      d₁ * e (v * t) + d₂ * e (-(v * t)) := by
  unfold ta2Poly
  have : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [this]
  simp [Finset.sum_insert]
  ring

theorem ta2_poly_of_F (a : ℝ) (n : ℕ) (F : Finset ℤ) (c : ℤ → ℂ)
    (hF : F ⊆ Finset.Icc (-(n : ℤ)) n) (t : ℝ) :
    ta2Poly a n (fun k => if k ∈ F then c k else 0) t = ∑ k ∈ F, c k * e ((k : ℝ) * a * t) := by
  unfold ta2Poly
  have : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, (if k ∈ F then c k else 0) * e ((k : ℝ) * a * t) =
      if k ∈ F then c k * e ((k : ℝ) * a * t) else 0 := by
    intro k _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hF]

theorem ta2_not_irrational {x : ℝ} (h : ¬ Irrational x) : ∃ q : ℚ, x = q := by
  unfold Irrational at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.symm⟩

/-- Theorem A, α rational, all coefficients nonzero. -/
theorem relNoSol_rational (α v : ℝ) (hα : 0 < α) (hv : 0 < v) (hrat : ∃ q : ℚ, α = q)
    (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (β : ℝ) (g : ℝ → ℂ) (hg : MemLp g 2 volume)
    (hg0 : ¬ (g =ᵐ[volume] 0)) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0) :
    ¬ (∀ᵐ t ∂volume, g t * (e (-(β * α * t)) *
          ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) := by
  intro hrel
  obtain ⟨r, hr⟩ := hrat
  obtain ⟨hQne, hQnull⟩ := ta2_Q_nonzero v hv d₁ d₂ (Or.inl hd₁)
  refine ta2_frame g (fun t => e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t))
    (fun t => d₁ * e (v * t) + d₂ * e (-(v * t))) hg hg0 (ta2_P_null α hα F c β hc) hQnull
    hrel ?_
  intro S hSm hS1 hSpos hpos
  have hPp : ∀ x : ℝ, ‖e (-(β * α * (x + (r.den : ℝ)))) *
      ∑ k ∈ F, c k * e ((k : ℝ) * α * (x + (r.den : ℝ)))‖ =
      ‖e (-(β * α * x)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * x)‖ :=
    ta2_period_P_rat α r hr F c β
  by_cases hvr : ∃ r' : ℚ, v = r'
  · obtain ⟨r', hr'⟩ := hvr
    have hQp : ∀ x : ℝ, ‖d₁ * e (v * (x + (r'.den : ℝ))) + d₂ * e (-(v * (x + (r'.den : ℝ))))‖ =
        ‖d₁ * e (v * x) + d₂ * e (-(v * x))‖ := ta2_period_Q_rat v r' hr' d₁ d₂
    have hq : 0 < r'.den * r.den := Nat.mul_pos r'.den_pos r.den_pos
    refine ta2_prodA (fun t => ‖e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖)
      (fun t => ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖) (r'.den * r.den) hq ?_ ?_ S hSpos hpos
    · exact ta2_period_mul (fun t => ‖e (-(β * α * t)) *
        ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖) r.den hPp r'.den
    · have := ta2_period_mul (fun t => ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖) r'.den hQp r.den
      rw [Nat.mul_comm]
      exact this
  · have hirr : Irrational v := by
      intro h
      obtain ⟨y, hy⟩ := h
      exact hvr ⟨y, hy.symm⟩
    refine ta2_prodQ41 (fun t => ‖e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖)
      (fun t => ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖) r.den r.den_pos hPp v hv hirr 1 le_rfl
      (fun j => if j = 1 then d₁ else if j = -1 then d₂ else 0) ?_ ?_ S hSm hS1 hSpos hpos
    · obtain ⟨t, ht⟩ := hQne
      exact ⟨t, by rw [ta2_Q_as_poly]; exact ht⟩
    · intro t
      simp only [ta2_Q_as_poly]

/-- Theorem A, degenerate coefficients. -/
theorem relNoSol_degenerate (α v : ℝ) (hα : 0 < α) (hv : 0 < v) (F : Finset ℤ) (c : ℤ → ℂ)
    (d₁ d₂ : ℂ) (β : ℝ) (g : ℝ → ℂ) (hg : MemLp g 2 volume) (hg0 : ¬ (g =ᵐ[volume] 0))
    (hnt : (∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0)
    (hdeg : (∀ k ∈ F, c k = 0) ∨ d₁ = 0 ∨ d₂ = 0) :
    ¬ (∀ᵐ t ∂volume, g t * (e (-(β * α * t)) *
          ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) := by
  intro hrel
  by_cases hc : ∃ k ∈ F, c k ≠ 0
  · obtain ⟨hPne, hPsum⟩ := ta2_trig_nonzero α hα F c hc
    have hPnull := ta2_P_null α hα F c β hc
    by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0
    · have hz : d₁ = 0 ∨ d₂ = 0 := by
        rcases hdeg with h | h
        · obtain ⟨k, hk, hk'⟩ := hc; exact absurd (h k hk) hk'
        · exact h
      obtain ⟨κ, hκ, hQc⟩ := ta2_Q_const v d₁ d₂ hz hd
      obtain ⟨hQne, hQnull⟩ := ta2_Q_nonzero v hv d₁ d₂ hd
      refine ta2_frame g (fun t => e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t))
        (fun t => d₁ * e (v * t) + d₂ * e (-(v * t))) hg hg0 hPnull hQnull hrel ?_
      intro S hSm hS1 hSpos hpos
      by_cases hαr : ∃ r : ℚ, α = r
      · obtain ⟨r, hr⟩ := hαr
        refine ta2_prodA (fun t => ‖e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖)
          (fun t => ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖) r.den r.den_pos
          (ta2_period_P_rat α r hr F c β) (fun x => by simp only [hQc]) S hSpos hpos
      · have hirr : Irrational α := by
          intro h
          obtain ⟨y, hy⟩ := h
          exact hαr ⟨y, hy.symm⟩
        set n₀ : ℕ := F.sup Int.natAbs + 1 with hn₀
        have hF : F ⊆ Finset.Icc (-(n₀ : ℤ)) n₀ := by
          intro k hk
          have : k.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hk
          simp only [Finset.mem_Icc]
          omega
        refine ta2_prodP41 (fun t => ‖e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)‖)
          (fun t => ‖d₁ * e (v * t) + d₂ * e (-(v * t))‖) κ hκ hQc α hα hirr n₀
          (by omega) (fun k => if k ∈ F then c k else 0) ?_ ?_ S hSm hS1 hSpos hpos
        · obtain ⟨t, ht⟩ := hPne
          exact ⟨t, by rw [ta2_poly_of_F α n₀ F c hF]; exact ht⟩
        · intro t
          simp only [ta2_normP, ta2_poly_of_F α n₀ F c hF]
    · push Not at hd
      obtain ⟨h1, h2⟩ := hd
      apply hg0
      filter_upwards [hrel, measure_eq_zero_iff_ae_notMem.mp hPnull] with t ht hP
      simp only [h1, h2, zero_mul, add_zero, mul_zero] at ht hP
      rcases mul_eq_zero.1 ht with h | h
      · simpa using h
      · exact absurd h hP
  · push Not at hc
    have hd : d₁ ≠ 0 ∨ d₂ ≠ 0 := by
      rcases hnt with h | h
      · obtain ⟨k, hk, hk'⟩ := h; exact absurd (hc k hk) hk'
      · exact h
    obtain ⟨hQne, hQnull⟩ := ta2_Q_nonzero v hv d₁ d₂ hd
    have hsum : ∑ k ∈ F, c k * e ((k : ℝ) * α * 0) = 0 := by
      exact Finset.sum_eq_zero (fun k hk => by rw [hc k hk, zero_mul])
    have h1 : ∀ᵐ t ∂volume, g (t - 1) = 0 := by
      filter_upwards [hrel, measure_eq_zero_iff_ae_notMem.mp hQnull] with t ht hQ
      have hs : ∑ k ∈ F, c k * e ((k : ℝ) * α * t) = 0 :=
        Finset.sum_eq_zero (fun k hk => by rw [hc k hk, zero_mul])
      rw [hs, mul_zero, mul_zero] at ht
      rcases mul_eq_zero.1 ht.symm with h | h
      · exact h
      · exact absurd h hQ
    apply hg0
    have := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).quasiMeasurePreserving.ae h1
    filter_upwards [this] with t ht
    simpa using ht

/-- Assembly of Theorem A from the irrational case (hypothesis `hirr`), the rational case
and the degenerate case. -/
theorem relNoSol_of_parts
    (hirr : ∀ α v : ℝ, 0 < α → 0 < v → Irrational α →
      ∀ (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (β : ℝ) (g : ℝ → ℂ),
        MemLp g 2 volume → ¬ (g =ᵐ[volume] 0) → d₁ ≠ 0 → d₂ ≠ 0 → (∃ k ∈ F, c k ≠ 0) →
        ¬ (∀ᵐ t ∂volume, g t * (e (-(β * α * t)) *
              ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
            g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t))))) :
    ∀ α v : ℝ, 0 < α → 0 < v → HRTRelNoSol α v := by
  intro α v hα hv
  unfold HRTRelNoSol
  intro F c d₁ d₂ β g hg hg0 hnt
  by_cases hdeg : (∀ k ∈ F, c k = 0) ∨ d₁ = 0 ∨ d₂ = 0
  · exact relNoSol_degenerate α v hα hv F c d₁ d₂ β g hg hg0 hnt hdeg
  · push Not at hdeg
    obtain ⟨hc, hd₁, hd₂⟩ := hdeg
    obtain ⟨k, hk, hk'⟩ := hc
    have hc' : ∃ k ∈ F, c k ≠ 0 := ⟨k, hk, hk'⟩
    by_cases hirrα : Irrational α
    · exact hirr α v hα hv hirrα F c d₁ d₂ β g hg hg0 hd₁ hd₂ hc'
    · exact relNoSol_rational α v hα hv (ta2_not_irrational hirrα) F c d₁ d₂ β g hg hg0 hd₁ hd₂ hc'

end HRTSym

end

end
