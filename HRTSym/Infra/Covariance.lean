module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic

/-!
# Unitary covariance operators on `L²(ℝ)`

Reflection and chirp multiplication, with their covariance identities for time-frequency shifts.
-/

public section

noncomputable section

open MeasureTheory

namespace HRTSym

theorem w4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [show 2 * Real.pi * Complex.I * ((x + y : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (x : ℂ)) + (2 * Real.pi * Complex.I * (y : ℂ)) by
        push_cast; ring, Complex.exp_add]

theorem w4_translation_apply_ae (a : ℝ) (f : L2R) :
    (translation a f : ℝ → ℂ) =ᵐ[volume] fun t => f (t - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

theorem w4_modulation_apply_ae (b : ℝ) (f : L2R) :
    (modulation b f : ℝ → ℂ) =ᵐ[volume] fun t => e (b * t) * f t :=
  (memLp_e_mul b f).coeFn_toLp

theorem w4_tfShift_apply_ae (z : ℝ × ℝ) (f : L2R) :
    (tfShift z f : ℝ → ℂ) =ᵐ[volume] fun t => e (z.2 * t) * f (t - z.1) := by
  change (modulation z.2 (translation z.1 f) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [w4_modulation_apply_ae z.2 (translation z.1 f),
    w4_translation_apply_ae z.1 f] with t hm ht
  rw [hm, ht]

theorem w4_mul_memLp (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hn : ∀ t, ‖m t‖ = 1) (f : L2R) : MemLp (fun t => m t * f t) 2 volume :=
  (Lp.memLp f).of_le (hm.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun t => by rw [norm_mul, hn t, one_mul])

def w4_mulLI (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hn : ∀ t, ‖m t‖ = 1) : L2R →ₗᵢ[ℂ] L2R where
  toFun f := (w4_mul_memLp m hm hn f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(w4_mul_memLp m hm hn (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((w4_mul_memLp m hm hn f).toLp _) ((w4_mul_memLp m hm hn g).toLp _),
      (w4_mul_memLp m hm hn f).coeFn_toLp, (w4_mul_memLp m hm hn g).coeFn_toLp]
      with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₅, h₂, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(w4_mul_memLp m hm hn (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((w4_mul_memLp m hm hn f).toLp _),
      (w4_mul_memLp m hm hn f).coeFn_toLp] with t h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₄, h₂, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(w4_mul_memLp m hm hn f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (hm.mul (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f)
    exact Filter.Eventually.of_forall fun t => by
      simp only [Pi.mul_apply, norm_mul, hn t, one_mul]

theorem w4_mul_apply_ae (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hn : ∀ t, ‖m t‖ = 1) (f : L2R) : (w4_mulLI m hm hn f : ℝ → ℂ) =ᵐ[volume]
      fun t => m t * f t := (w4_mul_memLp m hm hn f).coeFn_toLp

theorem w4_dilation_measurePreserving (c : ℝ) (hc : 0 < c) :
    MeasurePreserving (fun t : ℝ => c * t) (ENNReal.ofReal c • volume) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_smul (ENNReal.ofReal c)
    (by fun_prop : AEMeasurable (fun t : ℝ => c * t) volume)]
  rw [Real.map_volume_mul_left hc.ne']
  rw [abs_of_pos (inv_pos.mpr hc)]
  rw [smul_smul, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
    one_smul]

theorem w4_dilation_quasiMeasurePreserving (c : ℝ) (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ => c * t) volume volume := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_ne_zero_iff).2 hc
  exact (w4_dilation_measurePreserving c hc).quasiMeasurePreserving.mono_left
    (Measure.absolutelyContinuous_smul hc')

theorem w4_dilation_memLp (c : ℝ) (hc : 0 < c) (f : L2R) :
    MemLp (fun t => (Real.sqrt c : ℂ) * f (c * t)) 2 volume := by
  have hcomp : MemLp (fun t => f (c * t)) 2 (ENNReal.ofReal c • volume) :=
    (Lp.memLp f).comp_measurePreserving (w4_dilation_measurePreserving c hc)
  have hcompV : MemLp (fun t => f (c * t)) 2 volume := by
    have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_ne_zero_iff).2 hc
    simpa [smul_smul, ENNReal.inv_mul_cancel hc' (by simp)] using
      (hcomp.smul_measure (c := (ENNReal.ofReal c)⁻¹) (by simp [hc]))
  exact hcompV.const_mul (Real.sqrt c : ℂ)

theorem w4_dilation_lpNorm (c : ℝ) (hc : 0 < c) (f : L2R) :
    lpNorm (fun t => (Real.sqrt c : ℂ) * f (c * t)) 2 volume = lpNorm f 2 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (w4_dilation_memLp c hc f).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
  apply congrArg (fun x : ℝ => x ^ (2 : ℝ)⁻¹)
  calc
    (∫ t, ‖(Real.sqrt c : ℂ) * f (c * t)‖ ^ (2 : ℝ) ∂volume) =
        c * ∫ t, ‖f (c * t)‖ ^ (2 : ℝ) ∂volume := by
      calc
        (∫ t, ‖(Real.sqrt c : ℂ) * f (c * t)‖ ^ (2 : ℝ) ∂volume) =
            ∫ t, c * ‖f (c * t)‖ ^ (2 : ℝ) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun t => by
            change ‖(Real.sqrt c : ℂ) * f (c * t)‖ ^ (2 : ℝ) =
              c * ‖f (c * t)‖ ^ (2 : ℝ)
            have hsqrt_norm : ‖(Real.sqrt c : ℂ)‖ = Real.sqrt c := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c)]
            rw [norm_mul, hsqrt_norm, Real.rpow_two, Real.rpow_two, mul_pow,
              Real.sq_sqrt hc.le]
        _ = c * ∫ t, ‖f (c * t)‖ ^ (2 : ℝ) ∂volume := by rw [integral_const_mul]
    _ = c * (c⁻¹ * ∫ t, ‖f t‖ ^ (2 : ℝ) ∂volume) := by
      rw [MeasureTheory.Measure.integral_comp_mul_left
        (fun t => ‖f t‖ ^ (2 : ℝ)) c, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
    _ = ∫ t, ‖f t‖ ^ (2 : ℝ) ∂volume := by field_simp

def dilationLI (c : ℝ) (hc : 0 < c) : L2R →ₗᵢ[ℂ] L2R where
  toFun f := (w4_dilation_memLp c hc f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(w4_dilation_memLp c hc (f + g)).coeFn_toLp,
      (w4_dilation_quasiMeasurePreserving c hc).ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add ((w4_dilation_memLp c hc f).toLp _) ((w4_dilation_memLp c hc g).toLp _),
      (w4_dilation_memLp c hc f).coeFn_toLp, (w4_dilation_memLp c hc g).coeFn_toLp]
      with t h₁ h₂ h₃ h₄ h₅
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₃, Pi.add_apply, h₄, h₅, h₂, Pi.add_apply, mul_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(w4_dilation_memLp c hc (r • f)).coeFn_toLp,
      (w4_dilation_quasiMeasurePreserving c hc).ae_eq_comp (Lp.coeFn_smul r f),
      Lp.coeFn_smul r ((w4_dilation_memLp c hc f).toLp _),
      (w4_dilation_memLp c hc f).coeFn_toLp] with t h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₂
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₄, h₂, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(w4_dilation_memLp c hc f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    change lpNorm (fun t => (Real.sqrt c : ℂ) * f (c * t)) 2 volume = lpNorm f 2 volume
    exact w4_dilation_lpNorm c hc f

theorem dilationLI_apply_ae (c : ℝ) (hc : 0 < c) (f : L2R) :
    (dilationLI c hc f : ℝ → ℂ) =ᵐ[volume] fun t => (Real.sqrt c : ℂ) * f (c * t) :=
  (w4_dilation_memLp c hc f).coeFn_toLp

theorem dilationLI_surjective (c : ℝ) (hc : 0 < c) : Function.Surjective (dilationLI c hc) := by
  intro f
  refine ⟨dilationLI c⁻¹ (inv_pos.mpr hc) f, ?_⟩
  apply Lp.ext
  filter_upwards [dilationLI_apply_ae c hc (dilationLI c⁻¹ (inv_pos.mpr hc) f),
    (w4_dilation_quasiMeasurePreserving c hc).ae_eq_comp
      (dilationLI_apply_ae c⁻¹ (inv_pos.mpr hc) f)] with t h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂]
  have hroot : (Real.sqrt c : ℂ) * (Real.sqrt c⁻¹ : ℂ) = 1 := by
    have hrootR : Real.sqrt c * Real.sqrt (c⁻¹) = 1 := by
      rw [← Real.sqrt_mul hc.le (c⁻¹), mul_inv_cancel₀ hc.ne', Real.sqrt_one]
    exact_mod_cast hrootR
  have ht : c⁻¹ * (c * t) = t := by field_simp
  rw [← mul_assoc, ht, hroot, one_mul]

def dilation (c : ℝ) (hc : 0 < c) : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective (dilationLI c hc) (dilationLI_surjective c hc)

theorem dilation_tfShift (c : ℝ) (hc : 0 < c) (a b : ℝ) (f : L2R) :
    dilation c hc (tfShift (a, b) f) = tfShift (a / c, c * b) (dilation c hc f) := by
  change dilationLI c hc (tfShift (a, b) f) =
    tfShift (a / c, c * b) (dilationLI c hc f)
  apply Lp.ext
  filter_upwards [dilationLI_apply_ae c hc (tfShift (a, b) f),
    (w4_dilation_quasiMeasurePreserving c hc).ae_eq_comp
      (w4_tfShift_apply_ae (a, b) f),
    w4_tfShift_apply_ae (a / c, c * b) (dilationLI c hc f),
    (measurePreserving_sub_right volume (a / c)).quasiMeasurePreserving.ae_eq_comp
      (dilationLI_apply_ae c hc f)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄]
  rw [show b * (c * t) = (c * b) * t by ring,
    show c * t - a = c * (t - a / c) by field_simp]
  ring

theorem dilation_preserves_real (c : ℝ) (hc : 0 < c) (f : L2R)
    (hf : ∀ᵐ t ∂volume, (f t).im = 0) :
    ∀ᵐ t ∂volume, ((dilation c hc f) t).im = 0 := by
  change ∀ᵐ t ∂volume, ((dilationLI c hc f) t).im = 0
  filter_upwards [dilationLI_apply_ae c hc f,
    (w4_dilation_quasiMeasurePreserving c hc).ae hf]
    with t h₁ h₂
  rw [h₁]
  simp only [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
  simp [h₂]

def chirpLI (z : ℝ) : L2R →ₗᵢ[ℂ] L2R :=
  w4_mulLI (fun t => e (z * t ^ 2 / 2))
    ((continuous_e.comp (by fun_prop : Continuous fun t : ℝ => z * t ^ 2 / 2)).aestronglyMeasurable)
    (fun t => norm_e _)

theorem w4_chirp_apply_ae (z : ℝ) (f : L2R) :
    (chirpLI z f : ℝ → ℂ) =ᵐ[volume] fun t => e (z * t ^ 2 / 2) * f t := by
  exact w4_mul_apply_ae _ _ _ f

theorem chirpLI_surjective (z : ℝ) : Function.Surjective (chirpLI z) := by
  intro f
  refine ⟨chirpLI (-z) f, ?_⟩
  apply Lp.ext
  filter_upwards [w4_chirp_apply_ae z (chirpLI (-z) f),
    w4_chirp_apply_ae (-z) f] with t h₁ h₂
  rw [h₁, h₂]
  rw [← mul_assoc, ← w4_e_add]
  have hphase : z * t ^ 2 / 2 + (-z) * t ^ 2 / 2 = 0 := by ring
  rw [hphase]
  simp [e]

def chirp (z : ℝ) : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective (chirpLI z) (chirpLI_surjective z)

theorem reflection_apply_ae (f : L2R) :
    (Lp.compMeasurePreserving (fun t : ℝ => -t) (Measure.measurePreserving_neg volume) f : ℝ → ℂ) =ᵐ[volume]
      fun t => f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

def reflectionLI : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => -t) (Measure.measurePreserving_neg volume)

theorem reflectionLI_apply_ae (f : L2R) :
    (reflectionLI f : ℝ → ℂ) =ᵐ[volume] fun t => f (-t) := by
  exact reflection_apply_ae f

theorem reflectionLI_surjective : Function.Surjective reflectionLI := by
  intro f
  refine ⟨reflectionLI f, ?_⟩
  apply Lp.ext
  filter_upwards [reflectionLI_apply_ae (reflectionLI f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (reflectionLI_apply_ae f)] with t h₁ h₂
  rw [h₁]
  simpa only [Function.comp_apply, neg_neg] using h₂

def reflection : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective reflectionLI reflectionLI_surjective

theorem reflection_tfShift (a b : ℝ) (f : L2R) :
    reflection (tfShift (a, b) f) = tfShift (-a, -b) (reflection f) := by
  change reflectionLI (tfShift (a, b) f) = tfShift (-a, -b) (reflectionLI f)
  apply Lp.ext
  filter_upwards [reflectionLI_apply_ae (tfShift (a, b) f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (w4_tfShift_apply_ae (a, b) f),
    w4_tfShift_apply_ae (-a, -b) (reflectionLI f),
    (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
      (reflectionLI_apply_ae f)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 2
  <;> ring

theorem chirp_tfShift (z a b : ℝ) (f : L2R) :
    chirp z (tfShift (a, b) f) = e (-(z * a ^ 2 / 2)) • tfShift (a, b + z * a) (chirp z f) := by
  change chirpLI z (tfShift (a, b) f) =
    e (-(z * a ^ 2 / 2)) • tfShift (a, b + z * a) (chirpLI z f)
  apply Lp.ext
  filter_upwards [w4_chirp_apply_ae z (tfShift (a, b) f), w4_tfShift_apply_ae (a, b) f,
    w4_tfShift_apply_ae (a, b + z * a) (chirpLI z f), w4_chirp_apply_ae z f,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (w4_chirp_apply_ae z f),
    Lp.coeFn_smul (e (-(z * a ^ 2 / 2))) (tfShift (a, b + z * a) (chirpLI z f))]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply] at h₅
  rw [h₁, h₂, h₆, Pi.smul_apply, smul_eq_mul, h₃, h₅]
  simp only [← mul_assoc, ← w4_e_add]
  congr 2
  ring

/-- A unitary covariance transports linear independence to the transformed index set. -/
theorem w4_transport_linearIndependent {Λ : Set (ℝ × ℝ)}
    (U : L2R ≃ₗᵢ[ℂ] L2R) (g : L2R)
    (A : ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ → ℂ)
    (hcov : ∀ z ∈ Λ, U (tfShift z g) = c z • tfShift (A z) (U g))
    (hc : ∀ z ∈ Λ, ‖c z‖ = 1) (hA : Set.InjOn A Λ) :
    LinearIndependent ℂ (fun z : Λ => tfShift z.1 g) ↔
      LinearIndependent ℂ (fun z : A '' Λ => tfShift z.1 (U g)) := by
  classical
  let v : Λ → L2R := fun z => tfShift z.1 g
  let w : Λ → L2R := fun z => tfShift (A z.1) (U g)
  have hmap : LinearIndependent ℂ v ↔ LinearIndependent ℂ (U.toLinearMap ∘ v) := by
    constructor
    · intro hv
      exact hv.map' U.toLinearMap (LinearMap.ker_eq_bot.mpr U.injective)
    · intro hv
      have hv' := hv.map' U.symm.toLinearMap (LinearMap.ker_eq_bot.mpr U.symm.injective)
      simpa [v, Function.comp_def] using hv'
  have hcovfun : U.toLinearMap ∘ v = fun z => c z.1 • w z := by
    funext z
    exact hcov z.1 z.2
  have hcne : ∀ z : Λ, c z.1 ≠ 0 := by
    intro z hz
    have := hc z.1 z.2
    rw [hz, norm_zero] at this
    norm_num at this
  let u : Λ → ℂˣ := fun z => Units.mk0 (c z.1) (hcne z)
  have hscale : LinearIndependent ℂ (fun z : Λ => c z.1 • w z) ↔
      LinearIndependent ℂ w := by
    change LinearIndependent ℂ (u • w) ↔ LinearIndependent ℂ w
    exact LinearIndependent.units_smul_iff w u
  have hindex : LinearIndependent ℂ w ↔
      LinearIndependent ℂ (fun z : A '' Λ => tfShift z.1 (U g)) := by
    exact linearIndependent_equiv' (Equiv.Set.imageOfInjOn A Λ hA) rfl
  calc
    LinearIndependent ℂ v ↔ LinearIndependent ℂ (U.toLinearMap ∘ v) := hmap
    _ ↔ LinearIndependent ℂ w := by rw [hcovfun]; exact hscale
    _ ↔ LinearIndependent ℂ (fun z : A '' Λ => tfShift z.1 (U g)) := hindex

end HRTSym

end

end
