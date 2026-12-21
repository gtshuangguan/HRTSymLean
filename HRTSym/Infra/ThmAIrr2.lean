module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.ThmAIrr

/-!
# Theorem A, irrational `α`, `v` irrational: choosing the conjugate pair (packet TA1)

Measure-theoretic and Diophantine ingredients for route R-7: the function
`τ ↦ |S ∩ (τ - S)|` is positive somewhere and continuous, and the forward orbit
`M ↦ Mω - a₀ (mod 1)` is dense for irrational `ω`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped symmDiff

namespace HRTSym

lemma ta1_psi_pos_exists (S : Set ℝ) (hSm : MeasurableSet S) (hpos : 0 < volume S) :
    ∃ τ : ℝ, 0 < volume (S ∩ (fun t => τ - t) ⁻¹' S) := by
  by_contra hcon
  push Not at hcon
  set T : Set (ℝ × ℝ) := {p | p.2 ∈ S ∧ p.1 - p.2 ∈ S} with hT
  have hTm : MeasurableSet T :=
    (measurable_snd hSm).inter ((measurable_fst.sub measurable_snd) hSm)
  have h1 : (volume.prod volume) T = 0 := by
    rw [Measure.prod_apply hTm]
    have : ∀ τ : ℝ, volume (Prod.mk τ ⁻¹' T) = 0 := fun τ =>
      le_antisymm (hcon τ) bot_le
    simp [this]
  have h2 : (volume.prod volume) T = volume S * volume S := by
    rw [Measure.prod_apply_symm hTm]
    have : ∀ t : ℝ, volume ((fun τ : ℝ => (τ, t)) ⁻¹' T) =
        S.indicator (fun _ => volume S) t := by
      intro t
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
        have : (fun τ : ℝ => (τ, t)) ⁻¹' T = (fun τ : ℝ => τ + (-t)) ⁻¹' S := by
          ext τ
          simp [hT, ht, sub_eq_add_neg]
        rw [this, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem ht]
        have : (fun τ : ℝ => (τ, t)) ⁻¹' T = ∅ := by
          ext τ
          simp [hT, ht]
        rw [this]; simp
    simp_rw [this]
    rw [lintegral_indicator hSm]
    simp
  rw [h1] at h2
  exact (ENNReal.mul_pos hpos.ne' hpos.ne').ne h2

lemma ta1_psi_open (S : Set ℝ) (hSm : MeasurableSet S) (hfin : volume S ≠ ⊤) (τ₀ : ℝ)
    (h : 0 < volume (S ∩ (fun t => τ₀ - t) ⁻¹' S)) :
    ∀ᶠ τ in 𝓝 τ₀, 0 < volume (S ∩ (fun t => τ - t) ⁻¹' S) := by
  let φ : C(ℝ × ℝ, ℝ) := ⟨fun p => p.1 - p.2, by fun_prop⟩
  let f : ℝ → C(ℝ, ℝ) := fun τ => φ.curry τ
  have hf : Continuous f := φ.curry.continuous
  have hfapp : ∀ τ, ⇑(f τ) = fun t => τ - t := fun τ => rfl
  have hmp : ∀ τ, MeasurePreserving (f τ) volume volume := fun τ => by
    rw [hfapp]; exact Measure.measurePreserving_sub_left volume τ
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume)
    (l := 𝓝 τ₀) (f := f) (g := f τ₀) (s := S) hf.continuousAt
    (Eventually.of_forall hmp) (hmp τ₀) hSm.nullMeasurableSet hfin
  filter_upwards [ht.eventually (gt_mem_nhds h)] with τ hτ
  by_contra hz
  have hz' : volume (S ∩ (fun t => τ - t) ⁻¹' S) = 0 := by
    simpa using hz
  have hτ' : volume (((fun t => τ - t) ⁻¹' S) ∆ ((fun t => τ₀ - t) ⁻¹' S)) <
      volume (S ∩ (fun t => τ₀ - t) ⁻¹' S) := hτ
  have h1 : volume (S ∩ (fun t => τ₀ - t) ⁻¹' S) - volume (S ∩ (fun t => τ - t) ⁻¹' S) ≤
      volume (((fun t => τ - t) ⁻¹' S) ∆ ((fun t => τ₀ - t) ⁻¹' S)) := by
    refine le_measure_symmDiff.trans (measure_mono ?_)
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage] at hx ⊢
    tauto
  rw [hz', tsub_zero] at h1
  exact absurd hτ' (not_lt.mpr h1)

lemma ta1_walk (y r δ : ℝ) (hr : 0 < r) (hrδ : r < δ) :
    ∃ (K : ℕ) (l : ℤ), |y + (K : ℝ) * r - (l : ℝ)| < δ := by
  set l : ℤ := ⌈y⌉ with hl
  have hly : y ≤ (l : ℝ) := Int.le_ceil y
  set K : ℕ := ⌈((l : ℝ) - y) / r⌉₊ with hK
  have h1 : ((l : ℝ) - y) / r ≤ (K : ℝ) := Nat.le_ceil _
  have h2 : (K : ℝ) < ((l : ℝ) - y) / r + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hr.le)
  refine ⟨K, l, ?_⟩
  rw [abs_lt]
  have h3 : (l : ℝ) - y ≤ (K : ℝ) * r := by
    rw [div_le_iff₀ hr] at h1; exact h1
  have h4 : (K : ℝ) * r < (l : ℝ) - y + r := by
    have := (mul_lt_mul_of_pos_right h2 hr)
    rw [add_mul, div_mul_cancel₀ _ hr.ne'] at this
    linarith
  constructor <;> linarith

lemma ta1_forward_dense (ω : ℝ) (hω : Irrational ω) (a₀ x δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∃ M : ℕ, B ≤ M ∧ ∃ m : ℤ, |(M : ℝ) * ω - a₀ - (m : ℝ) - x| < δ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ω
    (show 0 < n₀ + 1 by omega)
  have hsmall : |(k : ℝ) * ω - j| < δ := by
    refine lt_of_le_of_lt hjk (lt_of_le_of_lt ?_ hn₀)
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hr0 : (k : ℝ) * ω - j ≠ 0 := by
    intro h
    apply hω
    refine ⟨(j : ℚ) / (k : ℚ), ?_⟩
    have : ω = (j : ℝ) / k := by
      field_simp; linarith
    rw [this]; push_cast; rfl
  set r : ℝ := (k : ℝ) * ω - j with hr
  set y₀ : ℝ := (B : ℝ) * ω - a₀ - x with hy₀
  have hkt : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  rcases lt_or_gt_of_ne hr0 with hneg | hposr
  · obtain ⟨K, l, hKl⟩ := ta1_walk (-y₀) (-r) δ (by linarith)
      (by have := abs_lt.mp hsmall; linarith [abs_of_neg hneg])
    refine ⟨B + K * k.toNat, by omega, (K : ℤ) * j - l, ?_⟩
    have : ((B + K * k.toNat : ℕ) : ℝ) * ω - a₀ - (((K : ℤ) * j - l : ℤ) : ℝ) - x =
        -(-y₀ + (K : ℝ) * (-r) - (l : ℝ)) := by
      push_cast
      rw [hkt, hr, hy₀]; ring
    rw [this, abs_neg]; exact hKl
  · obtain ⟨K, l, hKl⟩ := ta1_walk y₀ r δ hposr
      (by have := abs_lt.mp hsmall; linarith [abs_of_pos hposr])
    refine ⟨B + K * k.toNat, by omega, (K : ℤ) * j + l, ?_⟩
    have : ((B + K * k.toNat : ℕ) : ℝ) * ω - a₀ - (((K : ℤ) * j + l : ℤ) : ℝ) - x =
        y₀ + (K : ℝ) * r - (l : ℝ) := by
      push_cast
      rw [hkt, hr, hy₀]; ring
    rw [this]; exact hKl

lemma ta1_pair_param (S : Set ℝ) (hSm : MeasurableSet S) (hS1 : S ⊆ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < volume S) (ω : ℝ) (hω : Irrational ω) (hω0 : 0 < ω) (a₀ : ℝ) :
    ∃ M m : ℕ, 0 < volume (S ∩ (fun t => ((M : ℝ) * ω - a₀ - (m : ℝ)) - t) ⁻¹' S) := by
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hS1)
  obtain ⟨τ₀, hτ₀⟩ := ta1_psi_pos_exists S hSm hpos
  have hev := ta1_psi_open S hSm hfin τ₀ hτ₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨M, hM, m, hm⟩ := ta1_forward_dense ω hω a₀ τ₀ δ hδ ⌈(a₀ + 3) / ω⌉₊
  have hpsi := hball (y := (M : ℝ) * ω - a₀ - (m : ℝ)) (by
    rw [Real.dist_eq]
    have : (M : ℝ) * ω - a₀ - (m : ℝ) - τ₀ = (M : ℝ) * ω - a₀ - (m : ℝ) - τ₀ := rfl
    exact hm)
  obtain ⟨t, ht1, ht2⟩ := nonempty_of_measure_ne_zero hpsi.ne'
  have ht1' := hS1 ht1
  have ht2' := hS1 ht2
  simp only [Set.mem_Icc] at ht1' ht2'
  have hMω : a₀ + 3 ≤ (M : ℝ) * ω := by
    have h1 : (a₀ + 3) / ω ≤ (M : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hM
    rwa [div_le_iff₀ hω0] at h1
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.le
  refine ⟨M, m.toNat, ?_⟩
  have hmt : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  rw [hmt]
  exact hpsi

end HRTSym

end

end
