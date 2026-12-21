module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic

/-!
# Basic API for time-frequency shifts on `L²(ℝ)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRTSym

theorem w1_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [show 2 * Real.pi * Complex.I * ((x + y : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (x : ℂ)) + (2 * Real.pi * Complex.I * (y : ℂ)) by
        push_cast
        ring,
    Complex.exp_add]

theorem e_ne_zero (x : ℝ) : e x ≠ 0 := by
  unfold e
  exact Complex.exp_ne_zero _

theorem star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem translation_apply_ae (a : ℝ) (f : L2R) :
    (translation a f : ℝ → ℂ) =ᵐ[volume] fun t => f (t - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

theorem modulation_apply_ae (b : ℝ) (f : L2R) :
    (modulation b f : ℝ → ℂ) =ᵐ[volume] fun t => e (b * t) * f t :=
  (memLp_e_mul b f).coeFn_toLp

theorem tfShift_apply_ae (z : ℝ × ℝ) (f : L2R) :
    (tfShift z f : ℝ → ℂ) =ᵐ[volume] fun t => e (z.2 * t) * f (t - z.1) := by
  change (modulation z.2 (translation z.1 f) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [modulation_apply_ae z.2 (translation z.1 f),
    translation_apply_ae z.1 f] with t hm ht
  rw [hm, ht]

theorem norm_tfShift (z : ℝ × ℝ) (f : L2R) : ‖tfShift z f‖ = ‖f‖ :=
  (tfShift z).norm_map f

theorem tfShift_ne_zero (z : ℝ × ℝ) {f : L2R} (hf : f ≠ 0) : tfShift z f ≠ 0 := by
  intro h
  apply hf
  apply norm_eq_zero.mp
  rw [← norm_tfShift z f, h, norm_zero]

theorem continuous_translation_apply (f : L2R) :
    Continuous fun a : ℝ => translation a f := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let φ : ℝ → C(ℝ, ℝ) := fun a => ⟨fun t => t - a, by fun_prop⟩
  have hφ : Continuous φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry φ ?_
    change Continuous fun p : ℝ × ℝ => p.2 - p.1
    fun_prop
  change Continuous fun a : ℝ => Lp.compMeasurePreserving (φ a)
    (measurePreserving_sub_right volume a) f
  exact continuous_const.compMeasurePreservingLp hφ
    (fun a => measurePreserving_sub_right volume a) ENNReal.ofNat_ne_top

theorem continuous_modulation_apply (g : L2R) :
    Continuous fun b : ℝ => modulation b g := by
  rw [continuous_iff_continuousAt]
  intro b₀
  have hg := Lp.aestronglyMeasurable g
  have hce (c : ℝ) : Continuous fun t : ℝ => e (c * t) :=
    continuous_e.comp (continuous_const.mul continuous_id)
  have hI : Continuous fun b : ℝ => inner ℂ (modulation b g) (modulation b₀ g) := by
    have heq : (fun b : ℝ => inner ℂ (modulation b g) (modulation b₀ g)) =
        fun b => ∫ t, starRingEnd ℂ (e (b * t) * g t) * (e (b₀ * t) * g t) := by
      funext b
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [modulation_apply_ae b g, modulation_apply_ae b₀ g] with t h₁ h₂
      rw [h₁, h₂, RCLike.inner_apply']
    rw [heq]
    refine continuous_of_dominated (bound := fun t => ‖g t‖ ^ 2) (fun b => ?_) (fun b => ?_)
      ?_ ?_
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable
        ((hce b).aestronglyMeasurable.mul hg)).mul ((hce b₀).aestronglyMeasurable.mul hg)
    · refine Eventually.of_forall fun t => le_of_eq ?_
      simp only [norm_mul, Complex.norm_conj, norm_e, one_mul]
      ring
    · exact (memLp_two_iff_integrable_sq_norm hg).1 (Lp.memLp g)
    · refine Eventually.of_forall fun t => ?_
      exact (Complex.continuous_conj.comp
        ((continuous_e.comp (continuous_id.mul continuous_const)).mul continuous_const)).mul
          continuous_const
  have hnorm : ∀ b : ℝ, ‖modulation b g - modulation b₀ g‖ ^ 2 =
      ‖g‖ ^ 2 - 2 * RCLike.re (inner ℂ (modulation b g) (modulation b₀ g)) + ‖g‖ ^ 2 := by
    intro b
    rw [@norm_sub_sq ℂ, LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hlim : Tendsto (fun b : ℝ => ‖modulation b g - modulation b₀ g‖ ^ 2) (𝓝 b₀) (𝓝 0) := by
    have hc : Continuous fun b : ℝ =>
        ‖g‖ ^ 2 - 2 * RCLike.re (inner ℂ (modulation b g) (modulation b₀ g)) + ‖g‖ ^ 2 := by
      have := RCLike.continuous_re.comp hI
      fun_prop
    have h₀ := hc.tendsto b₀
    rw [← hnorm b₀, sub_self, norm_zero, zero_pow two_ne_zero] at h₀
    simpa only [hnorm] using h₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem continuous_tfShift_apply (f : L2R) :
    Continuous fun z : ℝ × ℝ => tfShift z f := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let a₀ := z₀.1
  let b₀ := z₀.2
  let g := translation a₀ f
  have h₁ : Tendsto (fun z : ℝ × ℝ => ‖translation z.1 f - g‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((continuous_translation_apply f).comp (continuous_fst)).tendsto z₀)
  have h₂ : Tendsto (fun z : ℝ × ℝ => ‖modulation z.2 g - modulation b₀ g‖)
      (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((continuous_modulation_apply g).comp continuous_snd).tendsto z₀)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) (by simpa using h₁.add h₂)
  calc ‖tfShift z f - tfShift z₀ f‖
      = ‖modulation z.2 (translation z.1 f) - modulation b₀ g‖ := by rfl
    _ ≤ ‖translation z.1 f - g‖ + ‖modulation z.2 g - modulation b₀ g‖ := by
      calc
        _ = ‖(modulation z.2 (translation z.1 f) - modulation z.2 g) +
              (modulation z.2 g - modulation b₀ g)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ = _ := by rw [← map_sub, LinearIsometry.norm_map]

theorem translation_comp (a c : ℝ) (f : L2R) :
    translation a (translation c f) = translation (a + c) f := by
  apply Lp.ext
  have h₂ := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
    (translation_apply_ae c f)
  filter_upwards [translation_apply_ae a (translation c f), h₂,
    translation_apply_ae (a + c) f] with t h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃]
  congr 1; ring

theorem modulation_comp (b d : ℝ) (f : L2R) :
    modulation b (modulation d f) = modulation (b + d) f := by
  apply Lp.ext
  filter_upwards [modulation_apply_ae b (modulation d f), modulation_apply_ae d f,
    modulation_apply_ae (b + d) f] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  have hphase : e ((b + d) * t) = e (b * t) * e (d * t) := by
    rw [← w1_e_add]
    congr 1
    ring
  calc
    e (b * t) * (e (d * t) * f t) = (e (b * t) * e (d * t)) * f t := by ring
    _ = e ((b + d) * t) * f t := by rw [← hphase]

theorem modulation_translation_comm (a b : ℝ) (f : L2R) :
    modulation b (translation a f) = e (a * b) • translation a (modulation b f) := by
  apply Lp.ext
  have h₄ := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
    (modulation_apply_ae b f)
  filter_upwards [modulation_apply_ae b (translation a f), translation_apply_ae a f,
    translation_apply_ae a (modulation b f), h₄,
    Lp.coeFn_smul (e (a * b)) (translation a (modulation b f))] with t h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₄
  rw [h₅, Pi.smul_apply, smul_eq_mul]
  rw [h₁, h₂, h₃, h₄]
  have hphase : e (a * b) * e (b * (t - a)) = e (b * t) := by
    rw [← w1_e_add]
    congr 1
    ring
  calc
    e (b * t) * f (t - a) = (e (a * b) * e (b * (t - a))) * f (t - a) := by rw [← hphase]
    _ = e (a * b) * (e (b * (t - a)) * f (t - a)) := by ring

theorem tfShift_zero (f : L2R) : tfShift (0, 0) f = f := by
  apply Lp.ext
  filter_upwards [tfShift_apply_ae (0, 0) f] with t h
  rw [h]
  simp [e]

theorem tfShift_add (z w : ℝ × ℝ) (f : L2R) :
    tfShift (z + w) f = e (z.1 * w.2) • tfShift z (tfShift w f) := by
  apply Lp.ext
  have h₃ := (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp
    (tfShift_apply_ae w f)
  filter_upwards [tfShift_apply_ae (z + w) f, tfShift_apply_ae z (tfShift w f), h₃,
    Lp.coeFn_smul (e (z.1 * w.2)) (tfShift z (tfShift w f))] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₃
  rw [h₄, Pi.smul_apply, smul_eq_mul]
  rw [h₁, h₂, h₃]
  have hphase : e ((z.2 + w.2) * t) =
      e (z.1 * w.2) * (e (z.2 * t) * e (w.2 * (t - z.1))) := by
    rw [← w1_e_add, ← w1_e_add]
    congr 1
    ring
  simp only [Prod.fst_add, Prod.snd_add]
  rw [show t - (z.1 + w.1) = t - z.1 - w.1 by abel]
  calc
    e ((z.2 + w.2) * t) * f (t - z.1 - w.1) =
        (e (z.1 * w.2) * (e (z.2 * t) * e (w.2 * (t - z.1)))) *
          f (t - z.1 - w.1) := by rw [hphase]
    _ = e (z.1 * w.2) * (e (z.2 * t) *
          (e (w.2 * (t - z.1)) * f (t - z.1 - w.1))) := by ring

def w1_add_index_equiv (Λ : Finset (ℝ × ℝ)) (ν : ℝ × ℝ) :
    ↥Λ ≃ ↥(Λ.image fun z => z + ν) where
  toFun z := ⟨z.1 + ν, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩
  invFun z := ⟨z.1 - ν, by
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp z.2
    rw [← hxz]
    simpa using hx⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    change (z.1 - ν) + ν = z.1
    exact sub_add_cancel _ _

theorem w1_tfShift_add_index (z ν : ℝ × ℝ) (g : L2R) :
    tfShift (z + ν) g = e (ν.1 * z.2) • tfShift ν (tfShift z g) := by
  rw [show z + ν = ν + z by ext <;> simp [add_comm]]
  exact tfShift_add ν z g

theorem linearIndependent_tfShift_translate (Λ : Finset (ℝ × ℝ)) (ν : ℝ × ℝ) (g : L2R) :
    LinearIndependent ℂ (fun z : ↥(Λ.image (· + ν)) => tfShift (z : ℝ × ℝ) g) ↔
      LinearIndependent ℂ (fun z : ↥Λ => tfShift (z : ℝ × ℝ) g) := by
  let ι : ↥Λ ≃ ↥(Λ.image fun z => z + ν) := w1_add_index_equiv Λ ν
  let c : ↥Λ → ℂˣ := fun z => Units.mk0 (e (ν.1 * (z : ℝ × ℝ).2)) (by
    intro h
    have hn := norm_e (ν.1 * (z : ℝ × ℝ).2)
    rw [h, norm_zero] at hn
    norm_num at hn)
  have hindex :
      LinearIndependent ℂ (fun z : ↥(Λ.image (· + ν)) => tfShift (z : ℝ × ℝ) g) ↔
        LinearIndependent ℂ (fun z : ↥Λ => tfShift (ι z : ℝ × ℝ) g) := by
    constructor
    · intro h
      have hc := h.comp ι ι.injective
      simpa [Function.comp_def, ι, w1_add_index_equiv] using hc
    · intro h
      have hc := h.comp ι.symm ι.symm.injective
      simpa [Function.comp_def, ι, w1_add_index_equiv] using hc
  have hphase : ∀ z : ↥Λ,
      tfShift (ι z : ℝ × ℝ) g = c z • tfShift ν (tfShift (z : ℝ × ℝ) g) := by
    intro z
    change tfShift ((z : ℝ × ℝ) + ν) g = _
    rw [w1_tfShift_add_index]
    rfl
  have hfamily :
      (fun z : ↥Λ => tfShift (ι z : ℝ × ℝ) g) =
        c • (fun z : ↥Λ => tfShift ν (tfShift (z : ℝ × ℝ) g)) := by
    funext z
    exact hphase z
  have hmap :
      LinearIndependent ℂ (fun z : ↥Λ => tfShift ν (tfShift (z : ℝ × ℝ) g)) ↔
        LinearIndependent ℂ (fun z : ↥Λ => tfShift (z : ℝ × ℝ) g) := by
    constructor
    · intro h
      exact LinearIndependent.of_comp (tfShift ν).toLinearMap h
    · intro h
      apply h.map' (tfShift ν).toLinearMap
      exact LinearMap.ker_eq_bot.mpr (tfShift ν).injective
  calc
    LinearIndependent ℂ (fun z : ↥(Λ.image (· + ν)) => tfShift (z : ℝ × ℝ) g)
        ↔ LinearIndependent ℂ (fun z : ↥Λ => tfShift (ι z : ℝ × ℝ) g) := hindex
    _ ↔ LinearIndependent ℂ (fun z : ↥Λ => tfShift ν (tfShift (z : ℝ × ℝ) g)) := by
      rw [hfamily, LinearIndependent.units_smul_iff]
    _ ↔ LinearIndependent ℂ (fun z : ↥Λ => tfShift (z : ℝ × ℝ) g) := hmap

theorem tfShift_mem_span_translate (Λ : Finset (ℝ × ℝ)) (ν l : ℝ × ℝ) (g : L2R) :
    tfShift (l + ν) g ∈ Submodule.span ℂ
        ((fun z : ℝ × ℝ => tfShift z g) '' (↑(Λ.image (· + ν)) : Set (ℝ × ℝ))) ↔
      tfShift l g ∈ Submodule.span ℂ
        ((fun z : ℝ × ℝ => tfShift z g) '' (↑Λ : Set (ℝ × ℝ))) := by
  classical
  let c (z : ℝ × ℝ) : ℂˣ := Units.mk0 (e (ν.1 * z.2)) (by
    intro h
    have hn := norm_e (ν.1 * z.2)
    rw [h, norm_zero] at hn
    norm_num at hn)
  let S : Set L2R := (fun z : ℝ × ℝ => tfShift z g) '' (↑Λ : Set (ℝ × ℝ))
  let T : Set L2R := (fun z : ℝ × ℝ => tfShift z g) ''
    (↑(Λ.image (· + ν)) : Set (ℝ × ℝ))
  have hST : Submodule.span ℂ T =
      Submodule.map (tfShift ν).toLinearMap (Submodule.span ℂ S) := by
    rw [Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro y ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      change tfShift (x + ν) g ∈ _
      rw [w1_tfShift_add_index]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨tfShift x g, ⟨x, hx, rfl⟩, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      have hgen : tfShift (x₀ + ν) g ∈ Submodule.span ℂ T :=
        Submodule.subset_span
          ⟨x₀ + ν, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩, rfl⟩
      have hgen' : e (ν.1 * x₀.2) • tfShift ν (tfShift x₀ g) ∈ Submodule.span ℂ T := by
        rw [← w1_tfShift_add_index]
        exact hgen
      exact (Submodule.smul_mem_iff_of_isUnit (p := Submodule.span ℂ T)
        (r := (c x₀ : ℂ)) (c x₀).isUnit).1 hgen'
  have hmem :
      tfShift (l + ν) g ∈ Submodule.span ℂ T ↔
        tfShift l g ∈ Submodule.span ℂ S := by
    have hmap : Function.Injective ((tfShift ν).toLinearMap : L2R →ₗ[ℂ] L2R) :=
      (tfShift ν).injective
    have hmap_mem (x : L2R) :
        (tfShift ν).toLinearMap x ∈
            Submodule.map (tfShift ν).toLinearMap (Submodule.span ℂ S) ↔
          x ∈ Submodule.span ℂ S := by
      rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hmap]
    have hphase := w1_tfShift_add_index l ν g
    rw [hST, hphase]
    rw [show e (ν.1 * l.2) • tfShift ν (tfShift l g) =
        (tfShift ν).toLinearMap (e (ν.1 * l.2) • tfShift l g) by simp]
    rw [hmap_mem]
    exact Submodule.smul_mem_iff_of_isUnit (p := Submodule.span ℂ S)
      (r := (c l : ℂ)) (c l).isUnit
  exact hmem

end HRTSym

end

