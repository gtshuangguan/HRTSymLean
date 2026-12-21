module

public import Mathlib
public import HRTSym.Frozen.Defs.BesicovitchCompactSubsets
public import HRTSym.Frozen.Defs.MarstrandSlicing

/-!
# Line intersection conditions in the plane

Finite vertical slices give null planar measure. Besicovitch compact subsets and
Marstrand slicing give the Hausdorff dimension bound. For total disconnectedness,
C2 makes vertical projection injective away from at most one abscissa; a compact
strip is then a continuous graph, and the chord argument rules it out.
-/

public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace HRTSym

def lineThrough (p v : ℝ × ℝ) : Set (ℝ × ℝ) := {x | ∃ s : ℝ, x = p + s • v}
def LineCondC1 (K : Set (ℝ × ℝ)) : Prop := ∀ p v : ℝ × ℝ, v ≠ 0 → (K ∩ lineThrough p v).encard ≤ 3
def LineCondC2 (K : Set (ℝ × ℝ)) : Prop := ∀ p q v : ℝ × ℝ, v ≠ 0 → 2 ≤ (K ∩ lineThrough p v).encard → 2 ≤ (K ∩ lineThrough q v).encard → lineThrough p v = lineThrough q v

lemma s4_finite_slice {K : Set (ℝ × ℝ)} (h1 : LineCondC1 K)
    (p v : ℝ × ℝ) (hv : v ≠ 0) : (K ∩ lineThrough p v).Finite :=
  Set.finite_of_encard_le_coe (h1 p v hv)

theorem measure_zero_of_C1 {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h1 : LineCondC1 K) : volume K = 0 := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hK.isClosed.measurableSet]
  have hf (x : ℝ) : (Prod.mk x ⁻¹' K).Finite := by
    apply Set.Finite.of_finite_image (f := Prod.mk x)
    · apply (s4_finite_slice h1 (x, 0) (0, 1) (by simp)).subset
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hy, y, by simp⟩
    · intro a _ b _ h
      exact (Prod.mk.inj h).2
  simp only [funext (fun x => (hf x).measure_zero volume), lintegral_zero]

theorem dimH_le_one_of_C1 (hBes : BesicovitchCompactSubsets)
    (hMar : MarstrandSlicing) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h1 : LineCondC1 K) : dimH K ≤ 1 := by
  by_contra hn
  have hl : (1 : ℝ≥0∞) < min (dimH K) 2 := lt_min (lt_of_not_ge hn) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hl
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht2 : (t : ℝ) ≤ 2 := by
    have := lt_of_lt_of_le ht' (min_le_right (dimH K) 2)
    exact_mod_cast this.le
  have hm : μH[(t : ℝ)] K = ⊤ := hausdorffMeasure_of_lt_dimH
    (lt_of_lt_of_le ht' (min_le_left _ _))
  obtain ⟨K', hsub, hc, hp, hf⟩ := hBes K t t.coe_nonneg hK hm
  obtain ⟨p, v, hv, hd⟩ := hMar K' t ht1 ht2 hc hp hf
  have hfin : (K' ∩ lineThrough p v).Finite :=
    (s4_finite_slice h1 p v hv).subset (Set.inter_subset_inter_left _ hsub)
  have hz := hfin.dimH_zero
  change dimH (K' ∩ lineThrough p v) = _ at hd
  rw [hz] at hd
  have : 0 < ENNReal.ofReal ((t : ℝ) - 1) := ENNReal.ofReal_pos.mpr (by linarith)
  exact this.ne' hd.symm

lemma s4_two_le_encard {S : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ S.encard := by
  rw [← Set.encard_pair hab]
  exact Set.encard_mono (Set.pair_subset ha hb)

lemma s4_slope_line (m c x : ℝ) :
    (x, m * x + c) ∈ lineThrough (0, c) (1, m) := by
  exact ⟨x, by ext <;> simp [add_comm, mul_comm]⟩

lemma s4_parallel_chords {K : Set (ℝ × ℝ)} (h2 : LineCondC2 K)
    {m c d x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hx₁ : (x₁, m*x₁+c) ∈ K) (hx₂ : (x₂, m*x₂+c) ∈ K)
    (hy₁ : (y₁, m*y₁+d) ∈ K) (hy₂ : (y₂, m*y₂+d) ∈ K) : c = d := by
  have he := h2 (0,c) (0,d) (1,m) (by simp)
    (s4_two_le_encard ⟨hx₁, s4_slope_line _ _ _⟩
      ⟨hx₂, s4_slope_line _ _ _⟩ (by intro h; exact hx (congrArg Prod.fst h)))
    (s4_two_le_encard ⟨hy₁, s4_slope_line _ _ _⟩
      ⟨hy₂, s4_slope_line _ _ _⟩ (by intro h; exact hy (congrArg Prod.fst h)))
  have hm : (0,c) ∈ lineThrough (0,d) (1,m) := by
    rw [← he]
    exact ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hm
  have hr0 : r = 0 := by simpa using (congrArg Prod.fst hr).symm
  simpa [hr0] using congrArg Prod.snd hr

lemma s4_vertical_chords {K : Set (ℝ × ℝ)} (h2 : LineCondC2 K)
    {x y a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : (x,a) ∈ K) (hb : (x,b) ∈ K)
    (hc : (y,c) ∈ K) (hd : (y,d) ∈ K) : x = y := by
  have mem (u z : ℝ) : (u,z) ∈ lineThrough (u,0) (0,1) :=
    ⟨z, by simp⟩
  have he := h2 (x,0) (y,0) (0,1) (by simp)
    (s4_two_le_encard ⟨ha, mem _ _⟩ ⟨hb, mem _ _⟩
      (by intro h; exact hab (congrArg Prod.snd h)))
    (s4_two_le_encard ⟨hc, mem _ _⟩ ⟨hd, mem _ _⟩
      (by intro h; exact hcd (congrArg Prod.snd h)))
  obtain ⟨r, hr⟩ := he ▸ mem x 0
  simpa using congrArg Prod.fst hr

lemma s4_two_crossings {a b u : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hu : u ∈ Ioo a b)
    (he : h a = h b) (hne : h u ≠ h a) :
    ∃ c x y, x ∈ Ioo a u ∧ y ∈ Ioo u b ∧ h x = c ∧ h y = c ∧ c ≠ h a := by
  let c := (h a + h u) / 2
  have hleft : ContinuousOn h (Icc a u) := hc.mono (Icc_subset_Icc le_rfl hu.2.le)
  have hright : ContinuousOn h (Icc u b) := hc.mono (Icc_subset_Icc hu.1.le le_rfl)
  rcases lt_or_gt_of_ne hne with hh | hh
  · have hca : h u < c ∧ c < h a := by dsimp [c]; constructor <;> linarith
    obtain ⟨x, hx, hxc⟩ := intermediate_value_Ioo' hu.1.le hleft hca
    obtain ⟨y, hy, hyc⟩ := intermediate_value_Ioo hu.2.le hright
      (show c ∈ Ioo (h u) (h b) by rw [← he]; exact hca)
    exact ⟨c, x, y, hx, hy, hxc, hyc, ne_of_lt hca.2⟩
  · have hca : h a < c ∧ c < h u := by dsimp [c]; constructor <;> linarith
    obtain ⟨x, hx, hxc⟩ := intermediate_value_Ioo hu.1.le hleft hca
    obtain ⟨y, hy, hyc⟩ := intermediate_value_Ioo' hu.2.le hright
      (show c ∈ Ioo (h b) (h u) by rw [← he]; exact hca)
    exact ⟨c, x, y, hx, hy, hxc, hyc, ne_of_gt hca.1⟩

/-- A nondegenerate continuous graph cannot satisfy both line conditions. -/
lemma s4_no_continuous_graph {K : Set (ℝ × ℝ)} (h1 : LineCondC1 K)
    (h2 : LineCondC2 K) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hsub : ∀ x ∈ Icc a b, (x, f x) ∈ K) : False := by
  let m := (f b - f a) / (b - a)
  let h := fun x => f x - m*x
  have hc : ContinuousOn h (Icc a b) := hf.sub (continuousOn_const.mul continuousOn_id)
  have he : h a = h b := by
    dsimp [h, m]
    field_simp
    ring
  have hn : ∃ u ∈ Icc a b, h u ≠ h a := by
    by_contra hn
    push Not at hn
    have hs : Icc a b ⊆ Prod.fst '' (K ∩ lineThrough (0, h a) (1,m)) := by
      intro x hx
      refine ⟨(x,f x), ⟨hsub x hx, ?_⟩, rfl⟩
      have hx' : f x = m*x + h a := by have := hn x hx; dsimp [h] at this; linarith
      rw [hx']
      exact s4_slope_line _ _ _
    exact (Set.Icc_infinite hab) (((s4_finite_slice h1 (0,h a) (1,m) (by simp)).image Prod.fst).subset hs)
  obtain ⟨u, hu, hne⟩ := hn
  have hui : u ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne hu.1 (by intro heq; apply hne; rw [← heq])
    · exact lt_of_le_of_ne hu.2 (by intro heq; apply hne; rw [heq, ← he])
  obtain ⟨c, x, y, hx, hy, hxc, hyc, hca⟩ := s4_two_crossings hc hui he hne
  have hxK : (x, m*x+c) ∈ K := by
    have := hsub x ⟨hx.1.le, (hx.2.trans hui.2).le⟩
    have eq : f x = m*x+c := by dsimp [h] at hxc; linarith
    rwa [eq] at this
  have hyK : (y, m*y+c) ∈ K := by
    have := hsub y ⟨(hui.1.trans hy.1).le, hy.2.le⟩
    have eq : f y = m*y+c := by dsimp [h] at hyc; linarith
    rwa [eq] at this
  have haK : (a, m*a+h a) ∈ K := by simpa [h] using hsub a ⟨le_rfl, hab.le⟩
  have hbK : (b, m*b+h a) ∈ K := by
    rw [he]
    simpa [h] using hsub b ⟨hab.le, le_rfl⟩
  exact hca (s4_parallel_chords h2 (ne_of_lt (hx.2.trans hy.1)) hab.ne hxK hyK haK hbK)

/-- On a compact strip with unique vertical fibres the projection has a continuous inverse. -/
lemma s4_no_compact_strip {K : Set (ℝ × ℝ)} (h1 : LineCondC1 K)
    (h2 : LineCondC2 K) {C : Set (ℝ × ℝ)} (hc : IsCompact C) (hCK : C ⊆ K)
    {a b : ℝ} (hab : a < b) (hsur : Icc a b ⊆ Prod.fst '' C)
    (hinj : Set.InjOn Prod.fst (C ∩ Prod.fst ⁻¹' Icc a b)) : False := by
  let D := C ∩ Prod.fst ⁻¹' Icc a b
  have hD : IsCompact D := hc.inter_right (isClosed_Icc.preimage continuous_fst)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let g : D → Icc a b := fun z => ⟨z.val.1, z.property.2⟩
  have hg : Continuous g := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
  have hbij : Function.Bijective g := by
    constructor
    · intro z w heq
      apply Subtype.ext
      exact hinj z.property w.property (congrArg Subtype.val heq)
    · intro z
      obtain ⟨w, hw, heq⟩ := hsur z.property
      exact ⟨⟨w, hw, by simp [heq]⟩, Subtype.ext heq⟩
  let e := (isHomeomorph_iff_continuous_bijective.mpr ⟨hg, hbij⟩).homeomorph
  let f : ℝ → ℝ := fun x => if hx : x ∈ Icc a b then (e.symm ⟨x,hx⟩).val.2 else 0
  have hf : ContinuousOn f (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hf' := continuous_snd.comp (continuous_subtypeVal.comp e.symm.continuous)
    convert hf' using 1
    ext x
    change f x.val = (e.symm x).val.2
    dsimp only [f]
    rw [dite_eq_left x.property]
  apply s4_no_continuous_graph h1 h2 hab hf
  intro x hx
  have hp := (e.symm ⟨x,hx⟩).property.1
  have heq : (e.symm ⟨x,hx⟩).val.1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  have hp' := hCK hp
  have hfval : f x = (e.symm ⟨x,hx⟩).val.2 := dite_eq_left hx
  have heq' : (x, f x) = (e.symm ⟨x,hx⟩).val := Prod.ext heq.symm hfval
  rw [heq']
  exact hp'

lemma s4_compact_preconnected_subsingleton {K C : Set (ℝ × ℝ)}
    (h1 : LineCondC1 K) (h2 : LineCondC2 K) (hc : IsCompact C)
    (hCK : C ⊆ K) (hconn : IsPreconnected C) : C.Subsingleton := by
  by_contra hn
  have hproj : ¬ (Prod.fst '' C).Subsingleton := by
    intro hp
    obtain ⟨z, hz, _, _, _⟩ := Set.not_subsingleton_iff.mp hn
    have hfin : C.Finite := by
      apply (s4_finite_slice h1 (z.1,0) (0,1) (by simp)).subset
      intro w hw
      refine ⟨hCK hw, w.2, ?_⟩
      have heq := hp (Set.mem_image_of_mem Prod.fst hw) (Set.mem_image_of_mem Prod.fst hz)
      ext <;> simp_all
    exact hn (hconn.isDiscrete_iff_subsingleton.mp hfin.isDiscrete)
  have hexxy : ∃ x y : ℝ, x ∈ Prod.fst '' C ∧ y ∈ Prod.fst '' C ∧ x < y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hproj
    rcases lt_or_gt_of_ne hxy with hh | hh
    · exact ⟨x,y,hx,hy,hh⟩
    · exact ⟨y,x,hy,hx,hh⟩
  obtain ⟨x,y,hx,hy,hlt⟩ := hexxy
  have hinterval : Icc x y ⊆ Prod.fst '' C :=
    (hconn.image _ continuous_fst.continuousOn).Icc_subset hx hy
  have hex : ∃ r : ℝ, ∀ z ∈ C, ∀ w ∈ C, z.1 = w.1 → z.1 ≠ r → z = w := by
    by_cases hd : ∃ z ∈ C, ∃ w ∈ C, z.1 = w.1 ∧ z ≠ w
    · obtain ⟨z, hz, w, hw, heq, hne⟩ := hd
      refine ⟨z.1, ?_⟩
      intro u hu v hv huv hur
      by_contra hne'
      have hz2 : z.2 ≠ w.2 := by intro h; exact hne (Prod.ext heq h)
      have hu2 : u.2 ≠ v.2 := by intro h; exact hne' (Prod.ext huv h)
      have hw' : (z.1,w.2) ∈ K := by simpa [heq] using hCK hw
      have hv' : (u.1,v.2) ∈ K := by simpa [huv] using hCK hv
      exact hur (s4_vertical_chords h2 hu2 hz2 (hCK hu) hv' (hCK hz) hw')
    · refine ⟨0, ?_⟩
      intro z hz w hw heq _
      by_contra hne
      exact hd ⟨z,hz,w,hw,heq,hne⟩
  obtain ⟨r, hr⟩ := hex
  have hj : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Icc x y ∧ r ∉ Icc a b := by
    by_cases h : r ≤ (x+y)/2
    · refine ⟨(x+3*y)/4, y, by linarith, ?_, ?_⟩
      · intro z hz; constructor <;> linarith [hz.1, hz.2]
      · intro hh; linarith [hh.1]
    · refine ⟨x, (3*x+y)/4, by linarith, ?_, ?_⟩
      · intro z hz; constructor <;> linarith [hz.1, hz.2]
      · intro hh; linarith [hh.2]
  obtain ⟨a,b,hab,hsub,hrab⟩ := hj
  apply s4_no_compact_strip h1 h2 hc hCK hab (hsub.trans hinterval)
  intro z hz w hw heq
  exact hr z hz.1 w hw.1 heq (by intro hh; exact hrab (hh ▸ hz.2))

theorem isTotallyDisconnected_of_C1_C2 {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h1 : LineCondC1 K) (h2 : LineCondC2 K) : IsTotallyDisconnected K := by
  intro C hC hconn
  have hcl : closure C ⊆ K := closure_minimal hC hK.isClosed
  have hs := s4_compact_preconnected_subsingleton h1 h2
    (hK.of_isClosed_subset isClosed_closure hcl) hcl hconn.closure
  intro x hx y hy
  exact hs (subset_closure hx) (subset_closure hy)

end HRTSym
end
end
