module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.FourierCov

/-!
# Exponential polynomials and two-point independence

Finite sums of the characters `t ↦ e (λ * t)` are analytic and have linearly independent
characters.  These facts give vertical-line independence of time-frequency shifts.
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

theorem expPoly_eq_zero_of_ae_zero (s : Finset ℝ) (c : ℝ → ℂ)
    (h : expPoly s c =ᵐ[volume] fun _ => 0) : ∀ t, expPoly s c t = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀⟩ := hnot
  have hnull := expPoly_zero_set_measure_zero s c ⟨t₀, ht₀⟩
  let Z : Set ℝ := {t | expPoly s c t = 0}
  have haeZ : ∀ᵐ t ∂volume, t ∈ Z := by
    filter_upwards [h] with t ht
    simpa [Z] using ht
  have hcompl : volume Zᶜ = 0 := ae_iff.mp haeZ
  have hcont : Continuous (expPoly s c) := by
    unfold expPoly
    refine continuous_finsetSum _ fun ν hν => ?_
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hmeas : MeasurableSet Z := by
    change MeasurableSet ((expPoly s c) ⁻¹' ({0} : Set ℂ))
    exact (isClosed_singleton.preimage hcont).measurableSet
  have huniv : volume (Set.univ : Set ℝ) = 0 := by
    calc
      volume (Set.univ : Set ℝ) = volume Z + volume Zᶜ :=
        (measure_add_measure_compl (μ := volume) hmeas).symm
      _ = 0 := by rw [hnull, hcompl]; simp
  rw [Real.volume_univ] at huniv
  exact ENNReal.top_ne_zero huniv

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

theorem w2_translation_apply_ae (a : ℝ) (g : L2R) :
    (translation a g : ℝ → ℂ) =ᵐ[volume] fun t => g (t - a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume a)

theorem w2_tfShift_apply_ae (a b : ℝ) (g : L2R) :
    (tfShift (a, b) g : ℝ → ℂ) =ᵐ[volume] fun t => e (b * t) * g (t - a) := by
  change (modulation b (translation a g) : ℝ → ℂ) =ᵐ[volume] _
  have hmod : (modulation b (translation a g) : ℝ → ℂ) =ᵐ[volume]
      fun t => e (b * t) * (translation a g) t :=
    (memLp_e_mul b (translation a g)).coeFn_toLp
  filter_upwards [hmod, w2_translation_apply_ae a g] with t hm ht
  rw [hm, ht]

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
    ae_all_iff.2 fun b => w2_tfShift_apply_ae a b g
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
  filter_upwards [w2_translation_apply_ae a g, hzero] with t ht hz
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

theorem w2_translation_zero (g : L2R) : translation 0 g = g := by
  apply Lp.ext
  filter_upwards [w2_translation_apply_ae 0 g] with t ht
  simpa using ht

theorem w2_modulation_zero (g : L2R) : modulation 0 g = g := by
  apply Lp.ext
  filter_upwards [modulation_apply_ae 0 g] with t ht
  simpa [e] using ht

theorem w2_pair_vertical_independent (a b d : ℝ) (g : L2R)
    (hab : b ≠ d) (hg : g ≠ 0) :
    LinearIndependent ℂ ![tfShift (a, b) g, tfShift (a, d) g] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro c e hrel
  let q : ℝ → ℂ := fun x => if x = b then c else if x = d then e else 0
  have hsum : ∑ x ∈ ({b, d} : Finset ℝ), q x • tfShift (a, x) g = 0 := by
    rw [Finset.sum_pair hab]
    simp [q, hab.symm, hrel]
  have hcoeff := w2_vertical_coeff_zero {b, d} a g hg q hsum
  have hc : q b = 0 := hcoeff b (by simp)
  have he : q d = 0 := hcoeff d (by simp)
  constructor
  · simpa [q, hab] using hc
  · simpa [q, hab, hab.symm] using he

theorem w2_translation_pair_independent (a d : ℝ) (g : L2R) (had : a ≠ d)
    (hg : g ≠ 0) :
    LinearIndependent ℂ ![translation a g, translation d g] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro c e hrel
  let H : L2R := fourierLI g
  have hH : H ≠ 0 := by
    intro h0
    apply hg
    exact fourierLI.injective (by simpa [H] using h0)
  have hFourier : c • modulation (-a) H + e • modulation (-d) H = 0 := by
    have hx := congrArg fourierLI hrel
    simpa [H, map_add, map_smul, w4_fourier_translation] using hx
  let q : ℝ → ℂ := fun x => if x = -a then c else if x = -d then e else 0
  have hneg : -a ≠ -d := by
    intro h
    exact had (neg_injective h)
  have hda : d ≠ a := Ne.symm had
  have hsum : ∑ x ∈ ({-a, -d} : Finset ℝ), q x • tfShift (0, x) H = 0 := by
    rw [Finset.sum_pair hneg]
    rw [show tfShift (0, -a) H = modulation (-a) H by
        change modulation (-a) (translation 0 H) = _
        rw [w2_translation_zero],
      show tfShift (0, -d) H = modulation (-d) H by
        change modulation (-d) (translation 0 H) = _
        rw [w2_translation_zero]]
    simp [q, hda, hFourier]
  have hcoeff := w2_vertical_coeff_zero {-a, -d} 0 H hH q hsum
  have hc : q (-a) = 0 := hcoeff (-a) (by simp)
  have he : q (-d) = 0 := hcoeff (-d) (by simp)
  constructor
  · simpa [q, hda] using hc
  · simpa [q, hda] using he

theorem w2_pair_same_modulation_independent (a d b : ℝ) (g : L2R) (had : a ≠ d)
    (hg : g ≠ 0) :
    LinearIndependent ℂ ![tfShift (a, b) g, tfShift (d, b) g] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro c e hrel
  change c • modulation b (translation a g) + e • modulation b (translation d g) = 0 at hrel
  have htranslations : c • translation a g + e • translation d g = 0 := by
    have hx := congrArg (modulation (-b)) hrel
    simp only [map_add, map_smul] at hx
    simpa [modulation_comp, w2_modulation_zero] using hx
  have hli := w2_translation_pair_independent a d g had hg
  exact hli.eq_zero_of_pair htranslations

theorem two_point_independent {z w : ℝ × ℝ} (g : L2R) (hg : g ≠ 0) (hzw : z ≠ w) :
    LinearIndependent ℂ ![tfShift z g, tfShift w g] := by
  by_cases ha : z.1 = w.1
  · rcases z with ⟨a, b⟩
    rcases w with ⟨d, e⟩
    change a = d at ha
    subst d
    have hb : b ≠ e := by
      intro h
      apply hzw
      cases h
      rfl
    exact w2_pair_vertical_independent a b e g hb hg
  · let q : ℝ := (w.2 - z.2) / (z.1 - w.1)
    have hfreq : z.2 + q * z.1 = w.2 + q * w.1 := by
      dsimp [q]
      field_simp [sub_ne_zero.mpr ha]
      ring
    let h : L2R := chirp q g
    have hh : h ≠ 0 := by
      intro h0
      apply hg
      exact (chirp q).injective (by simpa [h] using h0)
    have hli := w2_pair_same_modulation_independent z.1 w.1 (z.2 + q * z.1) h ha hh
    rw [LinearIndependent.pair_iff]
    intro c e hrel
    have hchirp : c • chirp q (tfShift z g) + e • chirp q (tfShift w g) = 0 := by
      have hx := congrArg (chirp q) hrel
      simpa [map_add, map_smul] using hx
    rw [chirp_tfShift q z.1 z.2 g, chirp_tfShift q w.1 w.2 g, ← hfreq] at hchirp
    have hscaled := hli.eq_zero_of_pair (by
      simpa [smul_smul, mul_assoc] using hchirp)
    have hcphase : HRTSym.e (-(q * z.1 ^ 2 / 2)) ≠ 0 := by
      intro he
      have hn := norm_e (-(q * z.1 ^ 2 / 2))
      rw [he, norm_zero] at hn
      norm_num at hn
    have hephase : HRTSym.e (-(q * w.1 ^ 2 / 2)) ≠ 0 := by
      intro he
      have hn := norm_e (-(q * w.1 ^ 2 / 2))
      rw [he, norm_zero] at hn
      norm_num at hn
    exact ⟨(mul_eq_zero.mp hscaled.1).resolve_right hcphase,
      (mul_eq_zero.mp hscaled.2).resolve_right hephase⟩

end HRTSym

end

end
