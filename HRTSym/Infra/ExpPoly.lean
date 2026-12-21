module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.FourierCov

/-!
# Exponential polynomials

Finite sums of the characters `t ↦ e (λ * t)` are analytic and have linearly independent
characters.
-/

public section

noncomputable section

open Filter MeasureTheory Topology

namespace HRTSym

/-- A finite exponential polynomial on the real line. -/
def expPoly (s : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ ν ∈ s, c ν * e (ν * t)

/-- The exponential character associated to a real frequency. -/
def w2Char (ν : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := e (ν * t.toAdd)
  map_one' := by simp [e]
  map_mul' x y := by
    simp only [toAdd_mul]
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem w2Char_injective : Function.Injective w2Char := by
  intro ν μ h
  have hkey : ∀ t : ℝ, ∃ n : ℤ, (ν - μ) * t = n := by
    intro t
    have heq := DFunLike.congr_fun h (Multiplicative.ofAdd t)
    simp only [w2Char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    push_cast at hn
    refine ⟨n, ?_⟩
    have hcoef : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcast : (((ν - μ) * t : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show ((ν - μ) * t : ℝ) = ν * t - μ * t by ring]
      push_cast
      calc
        (↑ν * ↑t - ↑μ * ↑t) * (2 * Real.pi * Complex.I) =
            (2 * Real.pi * Complex.I) * (↑ν * ↑t) -
              (2 * Real.pi * Complex.I) * (↑μ * ↑t) := by ring
        _ = ((2 * Real.pi * Complex.I) * (↑μ * ↑t) + (n : ℂ) * (2 * Real.pi * Complex.I)) -
              (2 * Real.pi * Complex.I) * (↑μ * ↑t) := by rw [hn]
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
    exact_mod_cast mul_right_cancel₀ hcoef hcast
  have hzero : ν - μ = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := hkey (1 / (2 * (ν - μ)))
    have hn' : (n : ℝ) = (1 / 2 : ℝ) := by
      calc
        (n : ℝ) = (ν - μ) * (1 / (2 * (ν - μ))) := hn.symm
        _ = 1 / 2 := by field_simp [hne]
    have hn'' : (2 * n : ℝ) = 1 := by norm_num [hn']
    have : (2 * n : ℤ) = 1 := by exact_mod_cast hn''
    omega
  exact sub_eq_zero.mp hzero

theorem linearIndependent_w2Char :
    LinearIndependent ℂ (fun ν : ℝ => (w2Char ν : Multiplicative ℝ → ℂ)) :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp _ w2Char_injective

theorem expPoly_zero_set_measure_zero (s : Finset ℝ) (c : ℝ → ℂ)
    (hnot : ∃ t, expPoly s c t ≠ 0) :
    volume {t : ℝ | expPoly s c t = 0} = 0 := by
  classical
  let Z : Set ℝ := {t | expPoly s c t = 0}
  have han : AnalyticOnNhd ℝ (expPoly s c) Set.univ := by
    intro t ht
    unfold expPoly
    have hsum : (fun x : ℝ => ∑ ν ∈ s, c ν * e (ν * x)) =
        ∑ ν ∈ s, fun x : ℝ => c ν * e (ν * x) := by
      funext x
      simp
    rw [hsum]
    apply s.analyticAt_sum
    intro ν hν
    have he : AnalyticAt ℝ (fun t : ℝ => e (ν * t)) t := by
      unfold e
      have harg : AnalyticAt ℝ
          (fun x : ℝ => (2 * Real.pi * Complex.I) * ((ν * x : ℝ) : ℂ)) t :=
        ((2 * Real.pi * Complex.I) •
          (Complex.ofRealCLM.comp (ν • ContinuousLinearMap.id ℝ ℝ))).analyticAt t
      exact analyticAt_cexp.restrictScalars.comp harg
    exact analyticAt_const.mul he
  obtain ⟨t₀, ht₀⟩ := hnot
  have hnoacc : ∀ t ∈ Z, ¬ AccPt t (𝓟 Z) := by
    intro t ht hacc
    have hf : ∃ᶠ x in 𝓝[≠] t, expPoly s c x = 0 := by
      exact (accPt_iff_frequently_nhdsNE.mp hacc).mono fun x hx => by
        simpa [Z] using hx
    have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ t) hf
    exact ht₀ (hzero (Set.mem_univ t₀))
  have hdisc : DiscreteTopology Z := discreteTopology_of_noAccPts hnoacc
  have hcountType : Countable Z := @countable_of_Lindelof_of_discrete Z _ inferInstance hdisc
  have hcount : Z.Countable := Set.countable_coe_iff.mp hcountType
  exact hcount.measure_zero volume

theorem expPoly_ne_zero_of_coeff (s : Finset ℝ) (c : ℝ → ℂ)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ s) (hc : c ν₀ ≠ 0) :
    ∃ t, expPoly s c t ≠ 0 := by
  by_contra hn
  push Not at hn
  let c' : ℝ → ℂ := fun ν => if ν ∈ s then c ν else 0
  let p : ℝ →₀ ℂ := Finsupp.onFinset s c' (by
    intro ν hν
    by_contra hνs
    simp [c', hνs] at hν)
  have hp : p = 0 := linearIndependent_w2Char.eq_zero_of_finsuppLinearCombination (by
    ext t
    change (∑ ν ∈ p.support, p ν • (w2Char ν : Multiplicative ℝ → ℂ)) t = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w2Char,
      MonoidHom.coe_mk, OneHom.coe_mk]
    have hsum : (∑ ν ∈ p.support, p ν * e (ν * t.toAdd)) =
        ∑ ν ∈ s, c' ν * e (ν * t.toAdd) := by
      apply Finset.sum_subset Finsupp.support_onFinset_subset
      intro ν hνs hν
      have hc0 : c' ν = 0 := by
        by_contra hcne
        apply hν
        exact Finsupp.mem_support_iff.mpr (by simpa [p] using hcne)
      simp [p, hc0]
    rw [hsum]
    simpa [expPoly, c'] using hn t.toAdd)
  have hcoeff := congrArg (fun q : ℝ →₀ ℂ => q ν₀) hp
  have hcoeff' : c ν₀ = 0 := by simpa [p, c', Finsupp.onFinset_apply, hν₀] using hcoeff
  exact hc hcoeff'

theorem ae_eq_zero_of_mul_expPoly (s : Finset ℝ) (c : ℝ → ℂ)
    (hnot : ∃ t, expPoly s c t ≠ 0) (g : ℝ → ℂ)
    (h : (fun t => expPoly s c t * g t) =ᵐ[volume] fun _ => 0) : g =ᵐ[volume] 0 := by
  have hnull : volume {t : ℝ | expPoly s c t = 0} = 0 := expPoly_zero_set_measure_zero s c hnot
  filter_upwards [h, measure_eq_zero_iff_ae_notMem.mp hnull] with t ht hP
  rcases mul_eq_zero.mp (by simpa only [Pi.zero_apply] using ht) with hPzero | hgzero
  · exact (hP hPzero).elim
  · exact hgzero

theorem w2_vertical_coeff_zero (s : Finset ℝ) (a : ℝ) (g : L2R) (hg : g ≠ 0)
    (c : ℝ → ℂ)
    (hlin : ∑ b ∈ s, c b • tfShift (a, b) g = 0) :
    ∀ b ∈ s, c b = 0 := by
  classical
  intro b hb
  by_contra hcb
  have hnotzero : ∃ t, expPoly s c t ≠ 0 := expPoly_ne_zero_of_coeff s c b hb hcb
  have hzeroAE : (fun t => (∑ b ∈ s, c b • tfShift (a, b) g) t) =ᵐ[volume]
      fun _ => 0 := (Lp.eq_zero_iff_ae_eq_zero).mp hlin
  have hsumRep := Lp.coeFn_fun_finsetSum s (fun b => c b • tfShift (a, b) g)
  have hterms : ∀ᵐ t ∂volume, ∀ b : ↥s,
      (c b • tfShift (a, (b : ℝ)) g) t = c b * (tfShift (a, (b : ℝ)) g) t :=
    ae_all_iff.2 fun b => Lp.coeFn_smul (c b) (tfShift (a, (b : ℝ)) g)
  have hshiftsSubtype : ∀ᵐ t ∂volume, ∀ b : ↥s,
      (tfShift (a, (b : ℝ)) g : ℝ → ℂ) t = e ((b : ℝ) * t) * g (t - a) :=
    ae_all_iff.2 fun b => tfShift_apply_ae (a, (b : ℝ)) g
  have hshifts : ∀ᵐ t ∂volume, ∀ b ∈ s,
      (tfShift (a, b) g : ℝ → ℂ) t = e (b * t) * g (t - a) :=
    hshiftsSubtype.mono fun t ht b hb => ht ⟨b, hb⟩
  have hmul : (fun t => expPoly s c t * g (t - a)) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hshifts, hzeroAE, hsumRep, hterms] with t ht hz hrep hterm
    have hpoint : ∑ b ∈ s, c b * (tfShift (a, b) g) t = 0 := by
      calc
        _ = ∑ b ∈ s, (c b • tfShift (a, b) g) t := by
          apply Finset.sum_congr rfl
          intro b hb'
          exact (hterm ⟨b, hb'⟩).symm
        _ = (∑ b ∈ s, c b • tfShift (a, b) g) t := hrep.symm
        _ = 0 := hz
    have hsum : ∑ b ∈ s, c b * (e (b * t) * g (t - a)) = 0 := by
      calc
        _ = ∑ b ∈ s, c b * (tfShift (a, b) g) t := by
          apply Finset.sum_congr rfl
          intro b hb'
          rw [ht b hb']
        _ = 0 := hpoint
    rw [expPoly, Finset.sum_mul]
    simpa [mul_assoc] using hsum
  have hzero : (fun t => g (t - a)) =ᵐ[volume] fun _ => 0 :=
    ae_eq_zero_of_mul_expPoly s c hnotzero _ hmul
  apply hg
  apply (translation a).injective
  apply Lp.ext
  filter_upwards [translation_apply_ae a g, hzero] with t ht hz
  rw [ht, hz]
  simp

theorem linearIndependent_tfShift_vertical (s : Finset ℝ) (a : ℝ) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun b : ↥s => tfShift (a, (b : ℝ)) g) := by
  classical
  have hli : LinearIndepOn ℂ (fun b : ℝ => tfShift (a, b) g) (↑s : Set ℝ) := by
    rw [linearIndepOn_finset_iff]
    intro c hlin b hb
    exact w2_vertical_coeff_zero s a g hg c hlin b hb
  exact hli.linearIndependent_restrict

theorem linearIndependent_tfShift_vertical_of_injective {ι : Type*} (a : ℝ) (b : ι → ℝ)
    (hb : Function.Injective b) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun i => tfShift (a, b i) g) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  exact (linearIndependent_tfShift_vertical (s.image b) a g hg).comp
    (fun i : s => ⟨b i, Finset.mem_image_of_mem b i.2⟩)
    (fun i j h => Subtype.ext (hb (congrArg Subtype.val h)))

end HRTSym

end

end
