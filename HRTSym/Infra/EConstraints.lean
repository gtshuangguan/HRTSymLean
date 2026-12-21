module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Infra.FourierCov
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.LineSets
import all HRTSym.Infra.LineSets

public section
noncomputable section
namespace HRTSym

-- Adapted from HRTLean Infra/ExpPoly.lean (one-dimensional characters).
def s5_charHom (b : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := e (b * t.toAdd)
  map_one' := by simp [e]
  map_mul' t u := by
    change e (b * (t.toAdd + u.toAdd)) = e (b*t.toAdd) * e (b*u.toAdd)
    rw [mul_add, w4_e_add]

theorem s5_charHom_injective : Function.Injective s5_charHom := by
  intro b c h
  have key (t : ℝ) : ∃ n : ℤ, (b-c)*t = n := by
    have he := DFunLike.congr_fun h (Multiplicative.ofAdd t)
    change e (b*t) = e (c*t) at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    push_cast at hn
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hh : (((b-c)*t : ℝ) : ℂ) * (2*Real.pi*Complex.I) =
        (n : ℂ)*(2*Real.pi*Complex.I) := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ hne hh
  by_contra hbc
  obtain ⟨n, hn⟩ := key (1 / (2*(b-c)))
  have hh : (2*n : ℝ) = 1 := by
    rw [← hn]
    field_simp
  have hh' : (2*n : ℤ) = 1 := by exact_mod_cast hh
  omega

theorem s5_characters_independent :
    LinearIndependent ℂ (fun b : ℝ => (s5_charHom b : Multiplicative ℝ → ℂ)) :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp _ s5_charHom_injective

set_option backward.isDefEq.respectTransparency false in
theorem s5_analytic_expSum {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (c : ι → ℂ) : AnalyticOnNhd ℝ (fun t : ℝ => ∑ i ∈ S, c i * e (b i*t)) Set.univ := by
  intro t _
  convert (Finset.analyticAt_sum S (f := fun i t => c i * e (b i*t)) (c := t) (𝕜 := ℝ) (by
  intro i _
  have hc : AnalyticAt ℂ (fun u : ℂ => c i * Complex.exp (2*Real.pi*Complex.I*u))
      ((b i*t : ℝ) : ℂ) := by fun_prop
  have hr : AnalyticAt ℝ (fun t : ℝ => ((b i*t : ℝ) : ℂ)) t := by
    exact (Complex.ofRealCLM.comp ((b i) • ContinuousLinearMap.id ℝ ℝ)).analyticAt t
  exact AnalyticAt.comp (f := fun t : ℝ => ((b i*t : ℝ) : ℂ)) (x := t)
    (hc.restrictScalars (𝕜 := ℝ)) hr)) using 1
  ext x
  simp only [Finset.sum_apply]

set_option backward.isDefEq.respectTransparency false in
theorem s5_expSum_ae_ne_zero {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb : Function.Injective b) (c : ι → ℂ) (i : ι) (hi : i ∈ S) (hc : c i ≠ 0) :
    ∀ᵐ (t : ℝ) ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), (∑ j ∈ S, c j * e (b j*t)) ≠ 0 := by
  classical
  rcases (s5_analytic_expSum S b c).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with hz | hn
  · have hl := s5_characters_independent.comp b hb
    have he : ∑ j ∈ S, c j • (s5_charHom (b j) : Multiplicative ℝ → ℂ) = 0 := by
      funext t
      simpa [s5_charHom, Finset.sum_apply, smul_eq_mul] using hz (Set.mem_univ t.toAdd)
    exact False.elim (hc ((linearIndependent_iff'.mp hl) S c he i hi))
  · have hh := ae_restrict_le_codiscreteWithin (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      MeasurableSet.univ hn
    rw [MeasureTheory.Measure.restrict_univ] at hh
    exact hh

open MeasureTheory in
theorem s5_modulations_independent {ι : Type*} (b : ι → ℝ)
    (hb : Function.Injective b) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun i => modulation (b i) g) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hcn
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hcn
  have hi' : c i ≠ 0 := by simpa using hi
  have hsum : ∀ᵐ t ∂volume, (∑ j ∈ c.support, c j * e (b j*t)) * g t = 0 := by
    have hh := Lp.coeFn_linearCombination c (fun j => modulation (b j) g)
    rw [hc] at hh
    have he : ∀ᵐ t ∂volume, ∀ j ∈ c.support,
        (modulation (b j) g : ℝ → ℂ) t = e (b j*t) * g t := by
      exact (Filter.eventually_all_finset c.support).mpr
        (fun j _ => w4_modulation_apply_ae (b j) g)
    filter_upwards [hh, he, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with t ht he hz
    rw [Finsupp.linearCombination_apply] at ht
    have ht' : (∑ j ∈ c.support, c j * (e (b j*t) * g t)) = 0 := by
      calc
        _ = ∑ j ∈ c.support, c j * (modulation (b j) g : ℝ → ℂ) t := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [he j hj]
        _ = 0 := by
          simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, hz] using ht.symm
    simpa only [Finset.sum_mul, mul_assoc] using ht'
  have hn := s5_expSum_ae_ne_zero c.support b hb c i (Finsupp.mem_support_iff.mpr hi') hi'
  apply hg
  apply Lp.ext
  filter_upwards [hsum, hn, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with t ht hn hz
  rw [hz]
  exact (mul_eq_zero.mp ht).resolve_left hn

theorem s5_vertical_independent {ι : Type*} (a : ℝ) (b : ι → ℝ)
    (hb : Function.Injective b) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun i => tfShift (a, b i) g) := by
  apply s5_modulations_independent b hb (translation a g)
  intro h
  apply hg
  exact (translation a).injective (by simpa using h)

theorem s5_transport {ι : Type*} (U : L2R ≃ₗᵢ[ℂ] L2R) (v w : ι → L2R)
    (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) (he : ∀ i, U (v i) = c i • w i)
    (hi : LinearIndependent ℂ w) : LinearIndependent ℂ v := by
  let u : ι → ℂˣ := fun i => Units.mk0 (c i) (hc i)
  have hh : LinearIndependent ℂ (fun i => c i • w i) :=
    (LinearIndependent.units_smul_iff w u).mpr hi
  have heq : (fun i => c i • w i) = U.toLinearMap ∘ v := by
    funext i
    exact (he i).symm
  rw [heq] at hh
  exact hh.of_comp U.toLinearMap

theorem s5_e_ne_zero (t : ℝ) : e t ≠ 0 := by
  intro h
  have := norm_e t
  simp [h] at this

set_option backward.isDefEq.respectTransparency false in
/-- Every family of distinct points on a line is independent. -/
theorem s5_line_independent (p v : ℝ × ℝ) (hv : v ≠ 0)
    (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun z : lineThrough p v => tfShift z.val g) := by
  classical
  have coord (z : lineThrough p v) : ∃ t : ℝ,
      z.val.1 = p.1 + t*v.1 ∧ z.val.2 = p.2 + t*v.2 := by
    have hz : z.val ∈ lineThrough p v := z.property
    simp only [lineThrough, Set.mem_ofPred_eq] at hz
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  by_cases hx : v.1 = 0
  · have hfst (z : lineThrough p v) : z.val.1 = p.1 := by
      obtain ⟨t, ht, _⟩ := coord z
      simpa [hx] using ht
    have hinj : Function.Injective (fun z : lineThrough p v => z.val.2) := by
      intro z w h
      exact Subtype.ext (Prod.ext ((hfst z).trans (hfst w).symm) h)
    have hi := s5_vertical_independent p.1 _ hinj g hg
    convert hi using 1
    funext z
    rw [← hfst z]
  · let r := -v.2/v.1
    have hz (z : lineThrough p v) : z.val.2 + r*z.val.1 = p.2+r*p.1 := by
      obtain ⟨t, ht, hu⟩ := coord z
      dsimp [r]
      rw [ht, hu]
      field_simp
      <;> ring
    have hinj : Function.Injective (fun z : lineThrough p v => -z.val.1) := by
      intro z w h
      have hx' : z.val.1 = w.val.1 := neg_injective h
      have h1 := hz z
      have h2 := hz w
      apply Subtype.ext
      apply Prod.ext hx'
      rw [hx'] at h1
      linarith
    refine s5_transport (chirp r) _
      (fun z : lineThrough p v => tfShift (z.val.1, z.val.2+r*z.val.1) (chirp r g))
      (fun z => e (-(r*z.val.1^2/2))) (fun _ => s5_e_ne_zero _) ?_ ?_
    · intro z
      exact chirp_tfShift r z.val.1 z.val.2 g
    refine s5_transport fourierLI _
      (fun z : lineThrough p v => tfShift (p.2+r*p.1, -z.val.1) (fourierLI (chirp r g)))
      (fun z => e (z.val.1*(z.val.2+r*z.val.1))) (fun _ => s5_e_ne_zero _) ?_ ?_
    · intro z
      rw [fourier_tfShift, hz z]
    apply s5_vertical_independent _ _ hinj
    intro h
    apply hg
    exact (chirp r).injective (fourierLI.injective (by simpa using h))

/-- An independent finite family in the failure set has no more members than
the original configuration. -/
theorem s5_card_le_of_independent (g : L2R) (Λ S : Finset (ℝ × ℝ))
    (hS : (S : Set (ℝ × ℝ)) ⊆ extensionFailureSet g Λ)
    (hi : LinearIndependent ℂ (fun z : S => tfShift z.val g)) :
    S.card ≤ Λ.card := by
  classical
  let T := Λ.image (fun z => tfShift z g)
  let V := Submodule.span ℂ (T : Set L2R)
  have hm (z : S) : tfShift z.val g ∈ V := by
    have hz := hS z.property
    simpa [extensionFailureSet, V, T, Finset.coe_image] using hz
  let f : S → V := fun z => ⟨tfShift z.val g, hm z⟩
  have hf : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp V.subtype
    exact hi
  have hd : Module.finrank ℂ V ≤ T.card := finrank_span_finset_le_card T
  have hc := hf.fintype_card_le_finrank
  rw [Fintype.card_coe] at hc
  exact hc.trans (hd.trans (Finset.card_image_le))

/-- Four points in the failure set cannot form an independent system when
the original configuration has three points (Proposition 5.2(ii)). -/
theorem s5_four_dependent (g : L2R) (Λ S : Finset (ℝ × ℝ))
    (hΛ : Λ.card = 3) (hS : S.card = 4)
    (hsub : (S : Set (ℝ × ℝ)) ⊆ extensionFailureSet g Λ) :
    ¬ LinearIndependent ℂ (fun z : S => tfShift z.val g) := by
  intro hi
  have := s5_card_le_of_independent g Λ S hsub hi
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The first line condition needs no use of Theorem A. -/
theorem s5_lineCondC1 (g : L2R) (hg : g ≠ 0) (Λ : Finset (ℝ × ℝ))
    (hΛ : Λ.card = 3) : LineCondC1 (extensionFailureSet g Λ) := by
  classical
  unfold LineCondC1
  intro p v hv
  by_contra hn
  have hh : (4 : ℕ∞) ≤ (extensionFailureSet g Λ ∩ lineThrough p v).encard := by
    exact Order.add_one_le_of_lt (lt_of_not_ge hn)
  obtain ⟨T, hsub, hcard⟩ := Set.exists_subset_encard_eq hh
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hcard
  let S := hfin.toFinset
  have hS : S.card = 4 := by
    have he : (S : Set (ℝ × ℝ)) = T := hfin.coe_toFinset
    have : (S.card : ℕ∞) = 4 := by rw [← Set.encard_coe_eq_coe_finsetCard, he, hcard]
    exact_mod_cast this
  have hmem (z : S) : z.val ∈ T := hfin.mem_toFinset.mp z.property
  have hs : (S : Set (ℝ × ℝ)) ⊆ extensionFailureSet g Λ := by
    intro z hz
    exact (hsub (by simpa [S] using hz)).1
  have hi := (s5_line_independent p v hv g hg).comp
    (fun z : S => (⟨z.val, (hsub (hmem z)).2⟩ : lineThrough p v))
    (by
      intro z w h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h')
  exact s5_four_dependent g Λ S hΛ hS hs hi


theorem s5_indep_transport (S T : Finset (ℝ × ℝ)) (U : L2R ≃ₗᵢ[ℂ] L2R) (g : L2R)
    (A : ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ → ℂ)
    (hcov : ∀ z ∈ S, U (tfShift z g) = c z • tfShift (A z) (U g))
    (hc : ∀ z ∈ S, ‖c z‖ = 1) (hA : Set.InjOn A S) (hT : A '' (S : Set (ℝ × ℝ)) = T) :
    LinearIndependent ℂ (fun z : S => tfShift (z : ℝ × ℝ) g) ↔
      LinearIndependent ℂ (fun z : T => tfShift (z : ℝ × ℝ) (U g)) := by
  have h := w4_transport_linearIndependent (Λ := (S : Set (ℝ × ℝ))) U g A c hcov hc hA
  rw [hT] at h
  exact h

section
variable (hA : ∀ (F : Finset ℤ), F.Nonempty → ∀ (a : ℝ), a ≠ 0 → ∀ (b₁ b₂ : ℝ), b₁ ≠ b₂ →
    ∀ (g : L2R), g ≠ 0 →
    LinearIndependent ℂ
      (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
        tfShift (z : ℝ × ℝ) g))
include hA

theorem s5_vertical_four (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hd : d₁ ≠ d₂) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun z : ↥({(a₁, b₁), (a₁, b₂), (a₂, d₁), (a₂, d₂)} : Finset (ℝ × ℝ)) =>
      tfShift (z : ℝ × ℝ) g) := by
  classical
  set S : Finset (ℝ × ℝ) := {(a₁, b₁), (a₁, b₂), (a₂, d₁), (a₂, d₂)} with hS
  let ν : ℝ × ℝ := (-a₁, -b₁)
  rw [← linearIndependent_tfShift_translate S ν g]
  have hδ : 0 < |b₂ - b₁| := abs_pos.mpr (sub_ne_zero.mpr hb.symm)
  set δ := |b₂ - b₁| with hδdef
  set c : ℝ := δ⁻¹ with hcdef
  have hc : 0 < c := inv_pos.mpr hδ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = c * (b₂ - b₁) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hb.symm) with h | h
    · refine ⟨-1, ?_⟩
      rw [hcdef, hδdef, abs_of_neg h]
      have : b₂ - b₁ ≠ 0 := h.ne
      push_cast
      field_simp
    · refine ⟨1, ?_⟩
      rw [hcdef, hδdef, abs_of_pos h]
      have : b₂ - b₁ ≠ 0 := h.ne'
      push_cast
      field_simp
  let A : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 / c, c * z.2)
  have hAinj : Function.Injective A := by
    intro z w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [A] at h1 h2
    apply Prod.ext
    · simpa [hc.ne'] using h1
    · exact mul_left_cancel₀ hc.ne' h2
  have ha' : (a₂ - a₁) / c ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ha.symm) hc.ne'
  have hbd : c * (d₁ - b₁) ≠ c * (d₂ - b₁) := by
    intro h
    exact hd (by have := mul_left_cancel₀ hc.ne' h; linarith)
  have hF : ({0, k} : Finset ℤ).Nonempty := ⟨0, by simp⟩
  have hT := hA {0, k} hF ((a₂ - a₁) / c) ha' (c * (d₁ - b₁)) (c * (d₂ - b₁)) hbd
    (dilation c hc g) (by
      intro h
      apply hg
      exact (dilation c hc).injective (by simpa using h))
  rw [← s5_indep_transport (S.image (· + ν)) _ (dilation c hc) g A (fun _ => 1)
    (fun z _ => by
      obtain ⟨a, b⟩ := z
      simpa [A] using dilation_tfShift c hc a b g)
    (fun _ _ => by simp) (hAinj.injOn) ?_] at hT
  · exact hT
  · rw [← Finset.coe_image]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      hS, ν, A]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · left; refine ⟨0, by simp, ?_⟩; simp [sub_eq_add_neg]
      · left; refine ⟨k, by simp, ?_⟩; simp [hk, sub_eq_add_neg]
      · right; left; simp [sub_eq_add_neg]
      · right; right; simp [sub_eq_add_neg]
    · rintro (⟨m, hm, rfl⟩ | rfl | rfl)
      · rcases (by simpa using hm : m = 0 ∨ m = k) with rfl | rfl
        · exact ⟨_, ⟨(a₁, b₁), by simp, rfl⟩, by simp [sub_eq_add_neg]⟩
        · exact ⟨_, ⟨(a₁, b₂), by simp, rfl⟩, by simp [hk, sub_eq_add_neg]⟩
      · exact ⟨_, ⟨(a₂, d₁), by simp, rfl⟩, by simp [sub_eq_add_neg]⟩
      · exact ⟨_, ⟨(a₂, d₂), by simp, rfl⟩, by simp [sub_eq_add_neg]⟩

theorem s5_oblique_four (r c d : ℝ) (hcd : c ≠ d) (z₁ z₂ w₁ w₂ : ℝ × ℝ)
    (hz₁ : z₁.2 + r * z₁.1 = c) (hz₂ : z₂.2 + r * z₂.1 = c)
    (hw₁ : w₁.2 + r * w₁.1 = d) (hw₂ : w₂.2 + r * w₂.1 = d)
    (hz : z₁.1 ≠ z₂.1) (hw : w₁.1 ≠ w₂.1) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun z : ↥({z₁, z₂, w₁, w₂} : Finset (ℝ × ℝ)) =>
      tfShift (z : ℝ × ℝ) g) := by
  classical
  obtain ⟨x₁, y₁⟩ := z₁
  obtain ⟨x₂, y₂⟩ := z₂
  obtain ⟨u₁, v₁⟩ := w₁
  obtain ⟨u₂, v₂⟩ := w₂
  simp only at hz₁ hz₂ hw₁ hw₂ hz hw
  let A₁ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + r * z.1)
  let A₂ : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, -z.1)
  set S : Finset (ℝ × ℝ) := {(x₁, y₁), (x₂, y₂), (u₁, v₁), (u₂, v₂)} with hS
  have hg' : fourierLI (chirp r g) ≠ 0 := by
    intro h
    apply hg
    exact (chirp r).injective (fourierLI.injective (by simpa using h))
  have hV := s5_vertical_four hA c d (-x₁) (-x₂) (-u₁) (-u₂) hcd
    (fun h => hz (neg_injective h)) (fun h => hw (neg_injective h)) _ hg'
  have hS2 : (S.image A₁).image A₂ = {(c, -x₁), (c, -x₂), (d, -u₁), (d, -u₂)} := by
    simp [S, A₁, A₂, Finset.image_insert, Finset.image_image, hz₁, hz₂, hw₁, hw₂]
  rw [← hS2] at hV
  have h1 := (s5_indep_transport (S.image A₁) _ fourierLI (chirp r g) A₂
    (fun z => e (z.1 * z.2))
    (fun z _ => by obtain ⟨a, b⟩ := z; exact fourier_tfShift a b _)
    (fun z _ => norm_e _)
    (fun z _ w _ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (neg_injective h2) h1)
    (Finset.coe_image).symm).mpr hV
  exact (s5_indep_transport S (S.image A₁) (chirp r) g A₁
    (fun z => e (-(r * z.1 ^ 2 / 2)))
    (fun z _ => by obtain ⟨a, b⟩ := z; exact chirp_tfShift r a b g)
    (fun z _ => norm_e _)
    (fun z _ w _ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [A₁] at h1 h2
      exact Prod.ext h1 (by rw [h1] at h2; linarith))
    (Finset.coe_image).symm).mpr h1

omit hA in
theorem s5_mem_line_oblique (p v z : ℝ × ℝ) (hv : v.1 ≠ 0) :
    z ∈ lineThrough p v ↔ z.2 + (-v.2 / v.1) * z.1 = p.2 + (-v.2 / v.1) * p.1 := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 : z.1 = p.1 + s * v.1 := by rw [hs]; simp
    have h2 : z.2 = p.2 + s * v.2 := by rw [hs]; simp
    rw [h1, h2]
    field_simp
    ring
  · intro h
    refine ⟨(z.1 - p.1) / v.1, ?_⟩
    apply Prod.ext
    · simp; field_simp; ring
    · simp
      field_simp at h ⊢
      linarith

omit hA in
theorem s5_mem_line_vertical (p v z : ℝ × ℝ) (hv1 : v.1 = 0) (hv : v ≠ 0) :
    z ∈ lineThrough p v ↔ z.1 = p.1 := by
  have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
  constructor
  · rintro ⟨s, hs⟩
    rw [hs]; simp [hv1]
  · intro h
    refine ⟨(z.2 - p.2) / v.2, ?_⟩
    apply Prod.ext
    · simp [hv1, h]
    · simp; field_simp; ring

theorem s5_lineCondC2 (g : L2R) (hg : g ≠ 0) (Λ : Finset (ℝ × ℝ))
    (hΛ : Λ.card = 3) : LineCondC2 (extensionFailureSet g Λ) := by
  classical
  unfold LineCondC2
  intro p q v hv h2p h2q
  by_contra hne
  have hp := Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by norm_num) h2p)
  have hq := Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by norm_num) h2q)
  obtain ⟨z₁, z₂, ⟨hz₁E, hz₁L⟩, ⟨hz₂E, hz₂L⟩, hz⟩ := hp
  obtain ⟨w₁, w₂, ⟨hw₁E, hw₁L⟩, ⟨hw₂E, hw₂L⟩, hw⟩ := hq
  obtain ⟨φ, hφ, hind_of⟩ : ∃ φ : ℝ × ℝ → ℝ,
      (∀ p z : ℝ × ℝ, z ∈ lineThrough p v ↔ φ z = φ p) ∧
      (∀ c d : ℝ, c ≠ d → ∀ z₁ z₂ w₁ w₂ : ℝ × ℝ, φ z₁ = c → φ z₂ = c → φ w₁ = d →
        φ w₂ = d → z₁ ≠ z₂ → w₁ ≠ w₂ →
        LinearIndependent ℂ (fun z : ↥({z₁, z₂, w₁, w₂} : Finset (ℝ × ℝ)) =>
          tfShift (z : ℝ × ℝ) g)) := by
    by_cases hv1 : v.1 = 0
    · refine ⟨fun z => z.1, fun p z => s5_mem_line_vertical p v z hv1 hv, ?_⟩
      intro c d hcd z₁ z₂ w₁ w₂ h1 h2 h3 h4 hz hw
      simp only at h1 h2 h3 h4
      have e1 : z₁ = (c, z₁.2) := Prod.ext h1 rfl
      have e2 : z₂ = (c, z₂.2) := Prod.ext h2 rfl
      have e3 : w₁ = (d, w₁.2) := Prod.ext h3 rfl
      have e4 : w₂ = (d, w₂.2) := Prod.ext h4 rfl
      have hz2 : z₁.2 ≠ z₂.2 := fun h => hz (Prod.ext (h1.trans h2.symm) h)
      have hw2 : w₁.2 ≠ w₂.2 := fun h => hw (Prod.ext (h3.trans h4.symm) h)
      have := s5_vertical_four hA c d z₁.2 z₂.2 w₁.2 w₂.2 hcd hz2 hw2 g hg
      rw [← e1, ← e2, ← e3, ← e4] at this
      exact this
    · refine ⟨fun z => z.2 + (-v.2 / v.1) * z.1, fun p z => s5_mem_line_oblique p v z hv1, ?_⟩
      intro c d hcd z₁ z₂ w₁ w₂ h1 h2 h3 h4 hz hw
      simp only at h1 h2 h3 h4
      refine s5_oblique_four hA (-v.2 / v.1) c d hcd z₁ z₂ w₁ w₂ h1 h2 h3 h4 ?_ ?_ g hg
      · intro h
        apply hz
        apply Prod.ext h
        rw [h] at h1
        linarith
      · intro h
        apply hw
        apply Prod.ext h
        rw [h] at h3
        linarith
  have hcd : φ p ≠ φ q := by
    intro h
    apply hne
    ext z
    rw [hφ p z, hφ q z, h]
  have a1 := (hφ p z₁).mp hz₁L
  have a2 := (hφ p z₂).mp hz₂L
  have b1 := (hφ q w₁).mp hw₁L
  have b2 := (hφ q w₂).mp hw₂L
  have hind := hind_of (φ p) (φ q) hcd z₁ z₂ w₁ w₂ a1 a2 b1 b2 hz hw
  have hne' : ∀ a b : ℝ × ℝ, φ a = φ p → φ b = φ q → a ≠ b :=
    fun a b ha hb h => hcd (by rw [← ha, ← hb, h])
  have hcard : ({z₁, z₂, w₁, w₂} : Finset (ℝ × ℝ)).card = 4 := by
    have n1 := hne' z₁ w₁ a1 b1
    have n2 := hne' z₁ w₂ a1 b2
    have n3 := hne' z₂ w₁ a2 b1
    have n4 := hne' z₂ w₂ a2 b2
    rw [Finset.card_insert_of_notMem (by simp [hz, n1, n2]),
      Finset.card_insert_of_notMem (by simp [n3, n4]), Finset.card_pair hw]
  have hsub : (({z₁, z₂, w₁, w₂} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      extensionFailureSet g Λ := by
    intro z hz'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl | rfl | rfl <;> assumption
  exact s5_four_dependent g Λ _ hΛ hcard hsub hind

end

/-- Propositions 5.2 (C1) and (C2) of the paper, conditional on Theorem A. -/
theorem eConstraints_of_thmA
    (hA : ∀ (F : Finset ℤ), F.Nonempty → ∀ (a : ℝ), a ≠ 0 → ∀ (b₁ b₂ : ℝ), b₁ ≠ b₂ →
      ∀ (g : L2R), g ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
          tfShift (z : ℝ × ℝ) g))
    (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ)) (hΛ : Λ₃.card = 3) :
    LineCondC1 (extensionFailureSet g Λ₃) ∧ LineCondC2 (extensionFailureSet g Λ₃) :=
  ⟨s5_lineCondC1 g hg Λ₃ hΛ, s5_lineCondC2 hA g hg Λ₃ hΛ⟩

end HRTSym
end
end
