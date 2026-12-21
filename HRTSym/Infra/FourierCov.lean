module

public import Mathlib.Analysis.Fourier.LpSpace
public import HRTSym.Infra.Covariance

/-!
# Fourier covariance on `L²(ℝ)`

The Fourier transform uses Mathlib's convention `𝓕 f (ξ) = ∫ e(-ξ t) f(t) dt`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform ContDiff ComplexInnerProductSpace

namespace HRTSym

def fourierLI : L2R ≃ₗᵢ[ℂ] L2R := Lp.fourierTransformₗᵢ ℝ ℂ

-- Adapted from HRTLean Infra/Moyal.lean, replacing `Rd d` with `ℝ`.
theorem w4_fourier_toLp_ae {h : ℝ → ℂ} (h1 : Integrable h)
    (h2 : MemLp h 2 volume) :
    ((𝓕 (h2.toLp h) : L2R) : ℝ → ℂ) =ᵐ[volume] 𝓕 h := by
  set u : L2R := 𝓕 (h2.toLp h) with hu
  have hloc1 : LocallyIntegrable (u : ℝ → ℂ) volume :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1
  have hloc : LocallyIntegrable (fun x => (u : ℝ → ℂ) x - 𝓕 h x) volume :=
    hloc1.sub hcont.locallyIntegrable
  have hzero := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  intro g hg hgs
  have hcg : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hdg : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  set φ : 𝓢(ℝ, ℂ) := hcg.toSchwartzMap hdg
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have hI1 : Integrable (fun x => g x • (u : ℝ → ℂ) x) :=
    hloc1.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
  have hI2 : Integrable (fun x => g x • 𝓕 h x) :=
    hcont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
  simp_rw [smul_sub]
  rw [integral_sub hI1 hI2, sub_eq_zero]
  have e1 : ∫ x, g x • (u : ℝ → ℂ) x = (u : 𝓢'(ℝ, ℂ)) φ := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
  have e2 : ∫ x, g x • 𝓕 h x = ∫ x, φ x • 𝓕 h x := by
    congr 1
  rw [e1, e2, hu, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  rw [integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by rw [hx])]
  rw [SchwartzMap.fourier_coe]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar
    continuous_inner φ.integrable h1
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp
  rw [hflip] at hswap
  exact hswap

theorem w4_fourier_toLp_memLp {h : ℝ → ℂ} (h1 : Integrable h)
    (h2 : MemLp h 2 volume) : MemLp (𝓕 h) 2 volume := by
  exact (Lp.memLp (𝓕 (h2.toLp h) : L2R)).ae_eq (w4_fourier_toLp_ae h1 h2)

theorem w4_fourierLI_toLp_ae {h : ℝ → ℂ} (h1 : Integrable h)
    (h2 : MemLp h 2 volume) :
    (fourierLI (h2.toLp h) : ℝ → ℂ) =ᵐ[volume] 𝓕 h := by
  change ((𝓕 (h2.toLp h) : L2R) : ℝ → ℂ) =ᵐ[volume] 𝓕 h
  exact w4_fourier_toLp_ae h1 h2

theorem w4_fourier_comp_sub (h : ℝ → ℂ) (a ξ : ℝ) :
    VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (fun t => h (t - a)) ξ =
      e (-a * ξ) * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h ξ := by
  have hcomp := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) h (-a)) ξ
  simp only [Function.comp_def, ← sub_eq_add_neg] at hcomp
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (fun t => h (t - a)) ξ =
    e (-a * ξ) * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h ξ
  rw [hcomp, Circle.smul_def, smul_eq_mul]
  congr 1
  simp only [innerₗ_apply_apply, Real.fourierChar_apply, e]
  have hinner : inner ℝ (-a) ξ = (-a) * ξ := Real.inner_apply _ _
  rw [hinner]
  congr 1
  push_cast
  ring_nf

theorem w4_fourier_translation (a : ℝ) (f : L2R) :
    fourierLI (translation a f) = modulation (-a) (fourierLI f) := by
  refine DenseRange.induction_on
    (p := fun f : L2R => fourierLI (translation a f) = modulation (-a) (fourierLI f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq
      (fourierLI.continuous.comp (translation a).continuous)
      ((modulation (-a)).continuous.comp fourierLI.continuous)
  · intro φ
    let φ' : ℝ → ℂ := φ
    have hφ1 : Integrable φ' := φ.integrable
    have hφ2 : MemLp φ' 2 volume := φ.memLp 2 (by norm_num)
    have hψ1 : Integrable (fun t => φ' (t - a)) := hφ1.comp_sub_right a
    have hψ2 : MemLp (fun t => φ' (t - a)) 2 volume :=
      hφ2.comp_measurePreserving (measurePreserving_sub_right volume a)
    have hS : φ.toLp 2 volume = hφ2.toLp _ := by
      apply Lp.ext
      filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume, hφ2.coeFn_toLp] with t h1 h2
      rw [h1, h2]
    have hT : translation a (φ.toLp 2 volume) = hψ2.toLp _ := by
      rw [hS]
      apply Lp.ext
      filter_upwards [w4_translation_apply_ae a (hφ2.toLp φ'), hψ2.coeFn_toLp,
        hφ2.coeFn_toLp.comp_tendsto
          (measurePreserving_sub_right volume a).quasiMeasurePreserving.tendsto_ae]
        with t h1 h2 h3
      rw [h1, h2]
      exact h3
    simp only [SchwartzMap.toLpCLM_apply]
    rw [hT, hS]
    apply Lp.ext
    filter_upwards [w4_fourierLI_toLp_ae hψ1 hψ2,
      w4_modulation_apply_ae (-a) (fourierLI (hφ2.toLp φ')),
      w4_fourierLI_toLp_ae hφ1 hφ2] with ξ h1 h2 h3
    rw [h1, h2, h3]
    exact w4_fourier_comp_sub φ' a ξ

theorem w4_fourier_modulation_integral (h : ℝ → ℂ) (b ξ : ℝ) :
    VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
        (fun t => e (b * t) * h t) ξ =
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h (ξ - b) := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul,
    Real.vector_fourierIntegral_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [smul_eq_mul]
    unfold e
    rw [← mul_assoc]
    rw [← Complex.exp_add]
    congr 2
    simp only [innerₗ_apply_apply, Real.inner_apply]
    push_cast
    ring

theorem w4_fourier_modulation (b : ℝ) (f : L2R) :
    fourierLI (modulation b f) = translation b (fourierLI f) := by
  refine DenseRange.induction_on
    (p := fun f : L2R => fourierLI (modulation b f) = translation b (fourierLI f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq
      (fourierLI.continuous.comp (modulation b).continuous)
      ((translation b).continuous.comp fourierLI.continuous)
  · intro φ
    let φ' : ℝ → ℂ := φ
    let h : ℝ → ℂ := fun t => e (b * t) * φ' t
    have hφ1 : Integrable φ' := φ.integrable
    have hφ2 : MemLp φ' 2 volume := φ.memLp 2 (by norm_num)
    have hAES : AEStronglyMeasurable h volume := by
      apply (((continuous_e.comp (continuous_const.mul continuous_id)).mul φ.continuous)).aestronglyMeasurable
    have h1 : Integrable h := hφ1.mono hAES (Filter.Eventually.of_forall fun t => by
      simp [h, norm_e])
    have h2 : MemLp h 2 volume := by
      apply hφ2.of_le hAES
      exact Filter.Eventually.of_forall fun t => by simp [h, norm_e]
    have hS : φ.toLp 2 volume = hφ2.toLp _ := by
      apply Lp.ext
      filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume, hφ2.coeFn_toLp] with t h₁ h₂
      rw [h₁, h₂]
    have hM : modulation b (hφ2.toLp φ') = h2.toLp h := by
      apply Lp.ext
      filter_upwards [w4_modulation_apply_ae b (hφ2.toLp φ'), h2.coeFn_toLp,
        hφ2.coeFn_toLp] with t h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    simp only [SchwartzMap.toLpCLM_apply]
    rw [hS, hM]
    apply Lp.ext
    filter_upwards [w4_fourierLI_toLp_ae h1 h2,
      w4_translation_apply_ae b (fourierLI (hφ2.toLp φ')),
      (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp
        (w4_fourierLI_toLp_ae hφ1 hφ2)] with ξ h₁ h₂ h₃
    simp only [Function.comp_apply] at h₃
    rw [h₁, h₂, h₃]
    exact w4_fourier_modulation_integral φ' b ξ

theorem fourier_tfShift (a b : ℝ) (f : L2R) :
    fourierLI (tfShift (a, b) f) =
      e (a * b) • tfShift (b, -a) (fourierLI f) := by
  calc
    fourierLI (tfShift (a, b) f) = fourierLI (modulation b (translation a f)) := rfl
    _ = translation b (fourierLI (translation a f)) := w4_fourier_modulation b _
    _ = translation b (modulation (-a) (fourierLI f)) := by
      rw [w4_fourier_translation a f]
    _ = e (a * b) • tfShift (b, -a) (fourierLI f) := by
      apply Lp.ext
      filter_upwards [w4_translation_apply_ae b (modulation (-a) (fourierLI f)),
        (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp
          (w4_modulation_apply_ae (-a) (fourierLI f)),
        Lp.coeFn_smul (e (a * b)) (tfShift (b, -a) (fourierLI f)),
        w4_tfShift_apply_ae (b, -a) (fourierLI f)] with t h₁ h₂ h₃ h₄
      simp only [Function.comp_apply] at h₂
      rw [h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄]
      rw [show (-a) * (t - b) = a * b + (-a) * t by ring, w4_e_add]
      exact mul_assoc _ _ _

end HRTSym

end

end
