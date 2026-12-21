module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.Covariance
public import HRTSym.Infra.FourierCov
public import HRTSym.Infra.ExpPoly

/-!
# Reduction of Theorem A to the normalized scalar relation
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- No nonzero L² solution of the normalized relation `g(t)P(t) = g(t-1)Q(t)`. -/
def HRTRelNoSol (α v : ℝ) : Prop :=
  ∀ (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (β : ℝ) (g : ℝ → ℂ),
    MemLp g 2 volume → ¬ (g =ᵐ[volume] 0) →
    ((∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) →
    ¬ (∀ᵐ t ∂volume, g t * (e (-(β * α * t)) *
          ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t))))

theorem w11_modulation_tfShift (m x y : ℝ) (f : L2R) :
    modulation m (tfShift (x, y) f) = tfShift (x, y + m) f := by
  change modulation m (modulation y (translation x f)) =
    modulation (y + m) (translation x f)
  rw [modulation_comp]
  rw [add_comm m y]

theorem w11_finset_subtype_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ) : (∑ x : ↥s, f x) = ∑ x ∈ s, f x := by
  classical
  calc
    (∑ x : ↥s, f x) = ∑ x ∈ s.attach, f x := by simp
    _ = ∑ x ∈ s, f x := s.sum_attach f

theorem w11_finset_subtype_sum' {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) : (∑ x : ↥s, f x) = ∑ x ∈ s, f x := by
  classical
  calc
    (∑ x : ↥s, f x) = ∑ x ∈ s.attach, f x := by simp
    _ = ∑ x ∈ s, f x := s.sum_attach f

theorem w11_sum_ae (F : Finset ℤ) (c : ℤ → ℂ) (g : L2R) :
    ((∑ k ∈ F, c k • tfShift ((0 : ℝ), (k : ℝ)) g : L2R) : ℝ → ℂ) =ᵐ[volume]
      fun t => ∑ k ∈ F, c k * (e ((k : ℝ) * t) * g (t - 0)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
    rw [Finset.sum_empty]
    simp
  | insert k F hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (c k • tfShift ((0 : ℝ), (k : ℝ)) g)
        (∑ k ∈ F, c k • tfShift ((0 : ℝ), (k : ℝ)) g),
      Lp.coeFn_smul (c k) (tfShift ((0 : ℝ), (k : ℝ)) g),
      tfShift_apply_ae ((0 : ℝ), (k : ℝ)) g, ih] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hk]

theorem w11_ae_of_not_li (F : Finset ℤ) (a : ℝ) (ha : a ≠ 0) (b₁ b₂ : ℝ) (hb : b₁ ≠ b₂)
    (g : L2R)
    (h : ¬ LinearIndependent ℂ
      (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
        tfShift (z : ℝ × ℝ) g)) :
    ∃ (c : ℤ → ℂ) (d₁ d₂ : ℂ), ((∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) ∧
      ∀ᵐ t ∂volume, (∑ k ∈ F, c k * e ((k : ℝ) * t)) * g t +
        (d₁ * e (b₁ * t) + d₂ * e (b₂ * t)) * g (t - a) = 0 := by
  classical
  set S : Finset (ℝ × ℝ) :=
    F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)} with hS
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨d, hsum, z0, hz0⟩ := h
  let d' : ℝ × ℝ → ℂ := fun z => if hz : z ∈ S then d ⟨z, hz⟩ else 0
  have hd'mem : ∀ z : ↥S, d' (z : ℝ × ℝ) = d z := by
    intro z
    simp [d', z.2]
  have hsumS : ∑ z ∈ S, d' z • tfShift z g = 0 := by
    rw [← w11_finset_subtype_sum' S (fun z => d' z • tfShift z g), ← hsum]
    apply Finset.sum_congr rfl
    intro z _
    rw [hd'mem z]
  have hinj : Function.Injective (fun k : ℤ => ((0 : ℝ), (k : ℝ))) := by
    intro k k' hk
    have := congrArg Prod.snd hk
    simpa using this
  have hn1 : ((a, b₁) : ℝ × ℝ) ∉ F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact ha (congrArg Prod.fst hk).symm
  have hn2 : ((a, b₂) : ℝ × ℝ) ∉ F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact ha (congrArg Prod.fst hk).symm
  have hne : ((a, b₁) : ℝ × ℝ) ≠ (a, b₂) := fun h' => hb (congrArg Prod.snd h')
  have hdisj : Disjoint (F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))))
      ({(a, b₁), (a, b₂)} : Finset (ℝ × ℝ)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · exact hn1 hz
    · rw [Finset.mem_singleton] at hz'
      subst hz'
      exact hn2 hz
  rw [hS, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ hxy => hinj hxy),
    Finset.sum_pair hne] at hsumS
  refine ⟨fun k => d' ((0 : ℝ), (k : ℝ)), d' (a, b₁), d' (a, b₂), ?_, ?_⟩
  · have hz0' : d' (z0 : ℝ × ℝ) ≠ 0 := by rw [hd'mem z0]; exact hz0
    have hmem : (z0 : ℝ × ℝ) ∈ F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪
        {(a, b₁), (a, b₂)} := z0.2
    rcases Finset.mem_union.mp hmem with hm | hm
    · obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hm
      left
      exact ⟨k, hk, by simpa [hkz] using hz0'⟩
    · rcases Finset.mem_insert.mp hm with hm | hm
      · right; left; simpa [hm] using hz0'
      · rw [Finset.mem_singleton] at hm
        right; right; simpa [hm] using hz0'
  · have hcoe := congrArg (fun f : L2R => (f : ℝ → ℂ)) hsumS
    filter_upwards [Lp.coeFn_add (∑ k ∈ F, d' ((0 : ℝ), (k : ℝ)) • tfShift ((0 : ℝ), (k : ℝ)) g)
        (d' (a, b₁) • tfShift (a, b₁) g + d' (a, b₂) • tfShift (a, b₂) g),
      Lp.coeFn_add (d' (a, b₁) • tfShift (a, b₁) g) (d' (a, b₂) • tfShift (a, b₂) g),
      Lp.coeFn_smul (d' (a, b₁)) (tfShift (a, b₁) g),
      Lp.coeFn_smul (d' (a, b₂)) (tfShift (a, b₂) g),
      tfShift_apply_ae (a, b₁) g, tfShift_apply_ae (a, b₂) g,
      w11_sum_ae F (fun k => d' ((0 : ℝ), (k : ℝ))) g,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
      (Filter.EventuallyEq.of_eq hcoe)] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, h5, h6, h7] at h9
    rw [h8] at h9
    simp only [sub_zero, Pi.zero_apply] at h9
    rw [← h9, Finset.sum_mul]
    simp only [mul_assoc]
    ring

theorem w11_core_pos (hh : ∀ α v : ℝ, 0 < α → 0 < v → HRTRelNoSol α v)
    (a : ℝ) (ha : 0 < a) (b₁ b₂ : ℝ) (hb : b₂ < b₁) (F : Finset ℤ) (c : ℤ → ℂ)
    (d₁ d₂ : ℂ) (hnt : (∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hrel : ∀ᵐ t ∂volume, (∑ k ∈ F, c k * e ((k : ℝ) * t)) * g t +
        (d₁ * e (b₁ * t) + d₂ * e (b₂ * t)) * g (t - a) = 0) : False := by
  set β : ℝ := (b₁ + b₂) / 2 with hβ
  set v : ℝ := a * (b₁ - b₂) / 2 with hv
  have hvpos : 0 < v := by
    rw [hv]; have : 0 < b₁ - b₂ := sub_pos.mpr hb
    positivity
  set G : L2R := dilationLI a ha g with hGdef
  have hG0 : G ≠ 0 := by
    intro h0
    apply hg
    apply norm_eq_zero.mp
    rw [← (dilationLI a ha).norm_map g]
    change ‖G‖ = 0
    rw [h0, norm_zero]
  have hGae : ¬ ((G : ℝ → ℂ) =ᵐ[volume] 0) := by
    intro h0
    exact hG0 (Lp.ext (h0.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm))
  have hnt' : (∃ k ∈ F, c k ≠ 0) ∨ -d₁ ≠ 0 ∨ -d₂ ≠ 0 := by
    rcases hnt with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (neg_ne_zero.mpr h))
    · exact Or.inr (Or.inr (neg_ne_zero.mpr h))
  refine hh a v ha hvpos F c (-d₁) (-d₂) β G (Lp.memLp G) hGae hnt' ?_
  filter_upwards [dilationLI_apply_ae a ha g,
    (measurePreserving_sub_right volume 1).quasiMeasurePreserving.ae_eq_comp
      (dilationLI_apply_ae a ha g),
    (w4_dilation_quasiMeasurePreserving a ha).ae hrel] with s h1 h2 h3
  simp only [Function.comp_apply] at h2 h3
  have hE1 : e (-(β * a * s)) * e (b₁ * (a * s)) = e (v * s) := by
    rw [← w1_e_add]; congr 1; rw [hβ, hv]; ring
  have hE2 : e (-(β * a * s)) * e (b₂ * (a * s)) = e (-(v * s)) := by
    rw [← w1_e_add]; congr 1; rw [hβ, hv]; ring
  have hS : ∑ k ∈ F, c k * e ((k : ℝ) * a * s) = ∑ k ∈ F, c k * e ((k : ℝ) * (a * s)) := by
    simp [mul_assoc]
  have hg1 : g (a * (s - 1)) = g (a * s - a) := by congr 1; ring
  rw [h1, h2, hS, hg1]
  linear_combination (((Real.sqrt a : ℂ)) * e (-(β * a * s))) * h3
    - ((Real.sqrt a : ℂ) * g (a * s - a) * d₁) * hE1
    - ((Real.sqrt a : ℂ) * g (a * s - a) * d₂) * hE2

theorem w11_core_pos' (hh : ∀ α v : ℝ, 0 < α → 0 < v → HRTRelNoSol α v)
    (a : ℝ) (ha : 0 < a) (b₁ b₂ : ℝ) (hb : b₁ ≠ b₂) (F : Finset ℤ) (c : ℤ → ℂ)
    (d₁ d₂ : ℂ) (hnt : (∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hrel : ∀ᵐ t ∂volume, (∑ k ∈ F, c k * e ((k : ℝ) * t)) * g t +
        (d₁ * e (b₁ * t) + d₂ * e (b₂ * t)) * g (t - a) = 0) : False := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · refine w11_core_pos hh a ha b₂ b₁ hlt F c d₂ d₁ ?_ g hg ?_
    · rcases hnt with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · filter_upwards [hrel] with t ht
      linear_combination ht
  · exact w11_core_pos hh a ha b₁ b₂ hgt F c d₁ d₂ hnt g hg hrel

theorem w11_core (hh : ∀ α v : ℝ, 0 < α → 0 < v → HRTRelNoSol α v)
    (a : ℝ) (ha : a ≠ 0) (b₁ b₂ : ℝ) (hb : b₁ ≠ b₂) (F : Finset ℤ) (c : ℤ → ℂ)
    (d₁ d₂ : ℂ) (hnt : (∃ k ∈ F, c k ≠ 0) ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hrel : ∀ᵐ t ∂volume, (∑ k ∈ F, c k * e ((k : ℝ) * t)) * g t +
        (d₁ * e (b₁ * t) + d₂ * e (b₂ * t)) * g (t - a) = 0) : False := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- reflect
    set g' : L2R := reflectionLI g with hg'def
    have hg'0 : g' ≠ 0 := by
      intro h0
      apply hg
      apply norm_eq_zero.mp
      rw [← reflectionLI.norm_map g]
      change ‖g'‖ = 0
      rw [h0, norm_zero]
    have hneginj : Function.Injective (fun k : ℤ => -k) := neg_injective
    refine w11_core_pos' hh (-a) (neg_pos.mpr hneg) (-b₁) (-b₂)
      (fun h => hb (neg_injective h)) (F.image (fun k : ℤ => -k)) (fun k => c (-k)) d₁ d₂
      ?_ g' hg'0 ?_
    · rcases hnt with ⟨k, hk, hck⟩ | h | h
      · left
        exact ⟨-k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, by simpa using hck⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hrel,
        reflectionLI_apply_ae g,
        (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
          (reflectionLI_apply_ae g)] with t h1 h2 h3
      simp only [Function.comp_apply] at h3
      rw [Finset.sum_image (fun x _ y _ hxy => hneginj hxy)] at *
      rw [h2, h3]
      have hsum : ∑ k ∈ F, c (-(-k)) * e (((-k : ℤ) : ℝ) * t) =
          ∑ k ∈ F, c k * e ((k : ℝ) * (-t)) := by
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_neg, neg_mul]
      rw [hsum]
      have hg1 : g (-(t - -a)) = g (-t - a) := by congr 1; ring
      rw [hg1]
      simp only [mul_neg, neg_mul] at h1 ⊢
      linear_combination h1
  · exact w11_core_pos' hh a hpos b₁ b₂ hb F c d₁ d₂ hnt g hg hrel

theorem thmA_of_relNoSol (h : ∀ α v : ℝ, 0 < α → 0 < v → HRTRelNoSol α v) :
    ∀ (F : Finset ℤ), F.Nonempty → ∀ (a : ℝ), a ≠ 0 → ∀ (b₁ b₂ : ℝ), b₁ ≠ b₂ →
      ∀ (g : L2R), g ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
          tfShift (z : ℝ × ℝ) g) := by
  intro F _ a ha b₁ b₂ hb g hg
  by_contra hnot
  obtain ⟨c, d₁, d₂, hnt, hrel⟩ := w11_ae_of_not_li F a ha b₁ b₂ hb g hnot
  exact w11_core h a ha b₁ b₂ hb F c d₁ d₂ hnt g hg hrel

end HRTSym

end
