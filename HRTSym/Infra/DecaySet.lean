module

public import Mathlib
public import HRTSym.Frozen.Defs.L2R
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.Selection
public import HRTSym.Infra.Orbit

/-! The decay set `S` of Section 2 (packet W10). -/

public section

namespace HRTSym

open MeasureTheory Filter Topology

/-- Tail summability: for a.e. `t ∈ (0,1]`, `‖g (t+n)‖ → 0` along `n : ℤ` cofinite. -/
theorem w10_tail_ae (g : ℝ → ℂ) (hgm : StronglyMeasurable g) (hg : MemLp g 2 volume) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)),
      Tendsto (fun n : ℤ => ‖g (t + n)‖) cofinite (𝓝 0) := by
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂volume < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := (2:ENNReal)) (by simp)
      (by simp) hgm.aestronglyMeasurable).1 hg.eLpNorm_lt_top
    simpa using this
  have hmeas : Measurable fun x => ‖g x‖ₑ ^ (2:ℝ) := hgm.measurable.eNorm.pow_const _
  have hsum : ∫⁻ t in Set.Ioc (0:ℝ) 1, ∑' n : ℤ, ‖g (t + n)‖ₑ ^ (2:ℝ) < ⊤ := by
    have h1 : ∀ n : ℤ, Measurable fun t : ℝ => ‖g (t + n)‖ₑ ^ (2:ℝ) := fun n =>
      (hgm.measurable.comp (measurable_id.add_const _)).eNorm.pow_const _
    rw [lintegral_tsum (fun n => (h1 n).aemeasurable)]
    have h2 : ∀ n : ℤ, ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖g (t + n)‖ₑ ^ (2:ℝ)
        = ∫⁻ x in Set.Ioc (n:ℝ) (n+1), ‖g x‖ₑ ^ (2:ℝ) := by
      intro n
      have hmp : MeasurePreserving (fun t : ℝ => t + (n:ℝ)) volume volume :=
        measurePreserving_add_right volume (n:ℝ)
      have := hmp.setLIntegral_comp_preimage (s := Set.Ioc (n:ℝ) (n+1)) measurableSet_Ioc hmeas
      rw [← this]
      congr 2
      ext x
      simp [Set.mem_Ioc]
    simp_rw [h2]
    rw [← lintegral_iUnion (fun n => measurableSet_Ioc)
      (Set.pairwise_disjoint_Ioc_intCast (α := ℝ))]
    rw [iUnion_Ioc_intCast, Measure.restrict_univ]
    exact hfin
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)), ∑' n : ℤ, ‖g (t + n)‖ₑ ^ (2:ℝ) < ⊤ := by
    refine ae_lt_top ?_ hsum.ne
    exact Measurable.tsum fun n =>
      (hgm.measurable.comp (measurable_id.add_const _)).eNorm.pow_const _
  filter_upwards [hae] with t ht
  have h0 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top ht.ne
  have h1 : Tendsto (fun n : ℤ => (‖g (t + n)‖ₑ ^ (2:ℝ)) ^ (1/2:ℝ)) cofinite (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto 0).comp h0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  have h2 : ∀ n : ℤ, (‖g (t + n)‖ₑ ^ (2:ℝ)) ^ (1/2:ℝ) = ENNReal.ofReal ‖g (t + n)‖ := by
    intro n
    rw [← ENNReal.rpow_mul]
    norm_num
  simp_rw [h2] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr (fun n => ?_)
  simp


theorem decaySet_exists (g P Q : ℝ → ℂ) (hg : MemLp g 2 volume) (hg0 : ¬ (g =ᵐ[volume] 0))
    (hP : volume {t | P t = 0} = 0) (hQ : volume {t | Q t = 0} = 0)
    (hrel : ∀ᵐ t ∂volume, g t * P t = g (t - 1) * Q t) :
    ∃ S : Set ℝ, S ⊆ Set.Icc 0 1 ∧ MeasurableSet S ∧ 0 < volume S ∧
      (∀ t ∈ S, ∀ n : ℤ, g (t + n) * P (t + n) = g (t + n - 1) * Q (t + n) ∧
          g (t + n) ≠ 0 ∧ P (t + n) ≠ 0 ∧ Q (t + n) ≠ 0) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ N : ℤ, (M : ℤ) ≤ |N| → ∀ t ∈ S, ‖g (t + N)‖ < ε) := by
  classical
  -- measurable modification
  set g' : ℝ → ℂ := hg.aestronglyMeasurable.mk g with hg'def
  have hg'm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'L : MemLp g' 2 volume := hg.ae_eq hgg'
  -- bad null set
  set U : Set ℝ := {t | g t ≠ g' t} ∪ {t | P t = 0} ∪ {t | Q t = 0} ∪
    {t | ¬ (g t * P t = g (t - 1) * Q t)} with hU
  have hU0 : volume U = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null ?_ hP) hQ) ?_
    · exact ae_iff.1 hgg'
    · exact ae_iff.1 hrel
  set N : Set ℝ := toMeasurable volume U with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [hNdef, measure_toMeasurable]; exact hU0
  have hUN : U ⊆ N := subset_toMeasurable _ _
  set Ω : Set ℝ := (⋃ n : ℤ, {x : ℝ | x - (n : ℝ) ∈ N})ᶜ with hΩdef
  have hΩ0 : volume Ωᶜ = 0 := by
    rw [hΩdef, compl_compl]; exact w6_zInteger_saturation_null N hN0
  have hΩm : MeasurableSet Ω := by
    refine (MeasurableSet.iUnion fun n => ?_).compl
    exact (measurable_sub_const (n : ℝ)) hNm
  have hΩmem : ∀ t, t ∈ Ω ↔ ∀ k : ℤ, t - (k : ℝ) ∉ N := by
    intro t; simp [hΩdef]
  have hΩshift : ∀ t ∈ Ω, ∀ n : ℤ, t + (n : ℝ) ∉ N := by
    intro t ht n
    have := (hΩmem t).1 ht (-n)
    simpa [sub_eq_add_neg] using this
  have hΩsub : ∀ t ∈ Ω, ∀ n : ℤ, t - (n : ℝ) ∈ Ω := by
    intro t ht n
    rw [hΩmem]
    intro k
    have := (hΩmem t).1 ht (n + k)
    simpa [sub_sub] using this
  have hN : ∀ u, u ∉ N → g u = g' u ∧ P u ≠ 0 ∧ Q u ≠ 0 ∧ g u * P u = g (u - 1) * Q u := by
    intro u hu
    have : u ∉ U := fun h => hu (hUN h)
    simp only [hU, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, ne_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    exact ⟨h1, h2, h3, h4⟩
  have hnz : ∀ u, u ∉ N → (g u ≠ 0 ↔ g (u - 1) ≠ 0) := by
    intro u hu
    obtain ⟨-, hPu, hQu, hr⟩ := hN u hu
    constructor
    · intro h h0
      rw [h0, zero_mul] at hr
      exact mul_ne_zero h hPu hr
    · intro h h0
      rw [h0, zero_mul] at hr
      exact mul_ne_zero h hQu hr.symm
  have hprop : ∀ t ∈ Ω, ∀ n : ℤ, g (t + n) ≠ 0 ↔ g t ≠ 0 := by
    intro t ht n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have hu := hΩshift t ht ((i : ℤ) + 1)
      have h1 := hnz _ hu
      have e : t + (((i : ℤ) + 1 : ℤ) : ℝ) - 1 = t + (i : ℤ) := by push_cast; ring
      rw [e] at h1
      rw [h1]; exact ih
    | pred i ih =>
      have hu := hΩshift t ht (-(i : ℤ))
      have h1 := hnz _ hu
      have e : t + ((-(i : ℤ) : ℤ) : ℝ) - 1 = t + ((-(i : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [e] at h1
      rw [← h1]; exact ih
  -- the set A
  set A : Set ℝ := Ω ∩ Set.Ioc 0 1 ∩ {t | g' t ≠ 0} with hAdef
  have hAm : MeasurableSet A :=
    (hΩm.inter measurableSet_Ioc).inter (hg'm.measurable (measurableSet_singleton 0).compl)
  have hAfin : volume A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Set.Ioc (0:ℝ) 1)) (by simp) (measure_mono ?_)
    exact fun x hx => hx.1.2
  have hApos : 0 < volume A := by
    by_contra hle
    have hA0 : volume A = 0 := le_antisymm (not_lt.1 hle) bot_le
    have hcov : {x | x ∈ Ω ∧ g' x ≠ 0} ⊆ ⋃ n : ℤ, {x : ℝ | x - (n : ℝ) ∈ A} := by
      intro x ⟨hxΩ, hx0⟩
      refine Set.mem_iUnion.2 ⟨⌈x⌉ - 1, ?_⟩
      have hc1 := Int.le_ceil x
      have hc2 := Int.ceil_lt_add_one x
      have hmem : x - ((⌈x⌉ - 1 : ℤ) : ℝ) ∈ Ω := hΩsub x hxΩ _
      refine ⟨⟨hmem, ?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · have hxN := (hΩmem x).1 hxΩ 0
        have hxN' : x ∉ N := by simpa using hxN
        have h1 : g x ≠ 0 := by rw [(hN x hxN').1]; exact hx0
        have h2 := (hprop x hxΩ (-(⌈x⌉ - 1))).2 h1
        have e : x + ((-(⌈x⌉ - 1) : ℤ) : ℝ) = x - ((⌈x⌉ - 1 : ℤ) : ℝ) := by push_cast; ring
        rw [e] at h2
        have hmN := (hΩmem _).1 hmem 0
        have hmN' : x - ((⌈x⌉ - 1 : ℤ) : ℝ) ∉ N := by simpa using hmN
        show g' _ ≠ 0
        rw [← (hN _ hmN').1]; exact h2
    have hnull : volume {x | x ∈ Ω ∧ g' x ≠ 0} = 0 := by
      refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
      rw [show {x : ℝ | x - (n : ℝ) ∈ A} = (fun x : ℝ => -(n : ℝ) + x) ⁻¹' A by
        ext x; change x - (n : ℝ) ∈ A ↔ -(n : ℝ) + x ∈ A
        rw [show x - (n : ℝ) = -(n : ℝ) + x by ring]]
      rw [measure_preimage_add]; exact hA0
    apply hg0
    have h1 : ∀ᵐ x ∂volume, x ∈ Ω := by
      rw [ae_iff]; exact hΩ0
    have h2 : ∀ᵐ x ∂volume, ¬ (x ∈ Ω ∧ g' x ≠ 0) := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hgg', h1, h2] with x hx1 hx2 hx3
    simp only [Pi.zero_apply]
    rw [hx1]
    by_contra hne
    exact hx3 ⟨hx2, hne⟩
  -- Egorov
  let F : ℕ → ℝ → ℝ := fun m t => max ‖g' (t + (m : ℝ))‖ ‖g' (t - (m : ℝ))‖
  have hFm : ∀ m, StronglyMeasurable (F m) := by
    intro m
    refine Measurable.stronglyMeasurable ?_
    exact ((hg'm.measurable.comp (measurable_id.add_const _)).norm).max
      ((hg'm.measurable.comp (measurable_id.sub_const _)).norm)
  have htail := w10_tail_ae g' hg'm hg'L
  rw [ae_restrict_iff' measurableSet_Ioc] at htail
  have hconv : ∀ᵐ x ∂volume, x ∈ A → Tendsto (fun m => F m x) atTop (𝓝 0) := by
    filter_upwards [htail] with x hx hxA
    have h := hx hxA.1.2
    have h1 : Tendsto (fun m : ℕ => ‖g' (x + (((m : ℤ) : ℤ) : ℝ))‖) atTop (𝓝 0) := by
      have := h.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
      rwa [Nat.cofinite_eq_atTop] at this
    have h2 : Tendsto (fun m : ℕ => ‖g' (x + (((-(m : ℤ)) : ℤ) : ℝ))‖) atTop (𝓝 0) := by
      have hinj : Function.Injective (fun m : ℕ => -(m : ℤ)) := by
        intro a b hab; simpa using hab
      have := h.comp hinj.tendsto_cofinite
      rwa [Nat.cofinite_eq_atTop] at this
    have h3 := h1.max h2
    simp only [max_self] at h3
    refine h3.congr (fun m => ?_)
    simp [F, sub_eq_add_neg]
  obtain ⟨T, hTA, hTm, hTle, hTU⟩ := tendstoUniformlyOn_of_ae_tendsto (f := F)
    (g := fun _ => (0:ℝ)) (μ := volume) (s := A) (ε := volume A / 2) hFm
    stronglyMeasurable_const hAm hAfin hconv (ENNReal.half_pos hApos.ne')
  set S : Set ℝ := A \ T with hSdef
  have hSpos : 0 < volume S := by
    by_contra hle
    have hS0 : volume S = 0 := le_antisymm (not_lt.1 hle) bot_le
    have : volume A ≤ volume S + volume T := by
      calc volume A = volume (S ∪ T) := by rw [hSdef, Set.sdiff_union_of_subset hTA]
        _ ≤ _ := measure_union_le _ _
    rw [hS0, zero_add] at this
    exact absurd (this.trans hTle) (not_le.2 (ENNReal.half_lt_self hApos.ne' hAfin))
  refine ⟨S, ?_, hAm.diff hTm, hSpos, ?_, ?_⟩
  · intro t ht
    have := ht.1.1.2
    exact ⟨this.1.le, this.2⟩
  · intro t ht n
    have htA := ht.1
    have htΩ : t ∈ Ω := htA.1.1
    have hu := hΩshift t htΩ n
    obtain ⟨-, hPu, hQu, hr⟩ := hN _ hu
    have ht0 : t ∉ N := by simpa using (hΩmem t).1 htΩ 0
    have h1 : g t ≠ 0 := by rw [(hN t ht0).1]; exact htA.2
    exact ⟨hr, (hprop t htΩ n).2 h1, hPu, hQu⟩
  · intro ε hε
    have hev := (Metric.tendstoUniformlyOn_iff.1 hTU) ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨M, fun N hN' t ht => ?_⟩
    have htΩ : t ∈ Ω := ht.1.1.1
    have hu := hΩshift t htΩ N
    have heq := (hN _ hu).1
    rw [heq]
    have hm : M ≤ N.natAbs := by
      have : (M : ℤ) ≤ (N.natAbs : ℤ) := by rwa [Int.abs_eq_natAbs] at hN'
      exact_mod_cast this
    have h1 := hM N.natAbs hm t ht
    simp only [Real.dist_eq, zero_sub, abs_neg] at h1
    have h2 : ‖g' (t + (N : ℝ))‖ ≤ F N.natAbs t := by
      have e0 : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
      rcases le_or_gt 0 N with h | h
      · have e : (N.natAbs : ℝ) = (N : ℝ) := by
          rw [e0]; exact abs_of_nonneg (by exact_mod_cast h)
        simp only [F, e]
        exact le_max_left _ _
      · have e : (N.natAbs : ℝ) = -(N : ℝ) := by
          rw [e0]; exact abs_of_neg (by exact_mod_cast h)
        simp only [F, e, sub_neg_eq_add]
        exact le_max_right _ _
    exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) h1)

end HRTSym
