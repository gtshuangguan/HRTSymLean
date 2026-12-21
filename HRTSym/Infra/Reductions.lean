module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.TfShiftBasic

/-!
# Conditional reductions for Theorem 3.1 and Corollary B.

These results take the frozen theorem statements as explicit hypotheses, so
they do not import any frozen theorem anchor.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRTSym

theorem thm31_of_thmA
    (hA : ∀ (F : Finset ℤ), F.Nonempty → ∀ (a : ℝ), a ≠ 0 → ∀ (b₁ b₂ : ℝ),
      b₁ ≠ b₂ → ∀ (g : L2R), g ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
          tfShift (z : ℝ × ℝ) g))
    (a b : ℝ) (hab : a * b ≠ 0) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (0, -1), (a, b), (a, -b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) := by
  have ha : a ≠ 0 := by
    intro h
    apply hab
    simp [h]
  have hb : b ≠ 0 := by
    intro h
    apply hab
    simp [h]
  have hbb : b ≠ -b := by
    intro h
    apply hb
    linarith
  have hF : ({-1, 0, 1} : Finset ℤ).Nonempty := by simp
  have h := hA {-1, 0, 1} hF a ha b (-b) hbb g hg
  let source : Finset (ℝ × ℝ) :=
    ({(-1 : ℤ), 0, 1} : Finset ℤ).image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪
      {(a, b), (a, -b)}
  let target : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (0, -1), (a, b), (a, -b)}
  have hsets :
      source = target := by
    ext z
    simp only [source, target, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨k, hk, hz⟩ | hz | hz)
      · rcases hk with hk | hk | hk
        · subst k; subst z; norm_num
        · subst k; subst z; norm_num
        · subst k; subst z; norm_num
      · subst z; norm_num
      · subst z; norm_num
    · rintro (hz | hz | hz | hz | hz)
      · subst z; left; exact ⟨0, by simp, by norm_num⟩
      · subst z; left; exact ⟨1, by simp, by norm_num⟩
      · subst z; left; exact ⟨-1, by simp, by norm_num⟩
      · subst z; right; left; rfl
      · subst z; right; right; rfl
  let e := Finset.equivOfEq hsets
  have hh := h.comp e.symm e.symm.injective
  have heval : ∀ z : ↥target, ((e.symm z : ↥source) : ℝ × ℝ) = z := by
    intro z
    exact congrArg Subtype.val (e.apply_symm_apply z)
  convert hh using 1
  · funext z
    change tfShift (z : ℝ × ℝ) g =
      tfShift ((e.symm z : ↥source) : ℝ × ℝ) g
    rw [← heval z]

private theorem w7_star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private theorem w7_star_tfShift (z : ℝ × ℝ) (f : L2R) :
    star (tfShift z f) = tfShift (z.1, -z.2) (star f) := by
  apply Lp.ext
  have hfshift := (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_star f)
  filter_upwards [Lp.coeFn_star (tfShift z f), tfShift_apply_ae z f,
    tfShift_apply_ae (z.1, -z.2) (star f), hfshift] with t hs h₁ h₂ hf
  simp only [Function.comp_apply] at hf
  calc
    (star (tfShift z f) : L2R) t = star ((tfShift z f : L2R) t) := hs
    _ = star (e (z.2 * t) * f (t - z.1)) := by rw [h₁]
    _ = e (-z.2 * t) * star (f (t - z.1)) := by
      rw [star_mul, w7_star_e]
      ring
    _ = e (-z.2 * t) * (star f) (t - z.1) := by
      change e (-z.2 * t) * star ((f : ℝ → ℂ) (t - z.1)) = _
      exact congrArg (fun w : ℂ => e (-z.2 * t) * w) hf.symm
    _ = (tfShift (z.1, -z.2) (star f) : L2R) t := h₂.symm

private theorem w7_star_add (f h : L2R) : star (f + h) = star f + star h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f + h), Lp.coeFn_add f h, Lp.coeFn_add (star f) (star h),
    Lp.coeFn_star f, Lp.coeFn_star h] with t h1 h2 h3 h4 h5
  rw [h1, h3]
  simp only [Pi.star_apply, Pi.add_apply] at *
  rw [h2]
  simp [h4, h5]

private theorem w7_star_smul (c : ℂ) (f : L2R) : star (c • f) = star c • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (star c) (star f),
    Lp.coeFn_star f] with t h1 h2 h3 h4
  rw [h1, h3]
  simp only [Pi.star_apply, Pi.smul_apply] at *
  rw [h2]
  simp [h4]

private theorem w7_star_real (g : L2R)
    (hreal : ∀ᵐ t ∂volume, (g t).im = 0) : star g = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star g, hreal] with t hstar ht
  rw [hstar]
  exact Complex.conj_eq_iff_im.mpr ht

private theorem w7_translation_eigen_false
    (g : L2R) (hg : g ≠ 0) (s : ℝ) (hs : s ≠ 0) (c : ℂ)
    (h : translation s g = c • g) : False := by
  let H : ℝ → ℝ := fun t => ‖g t‖ ^ 2
  let ψ : ℝ → ℝ := fun x => (1 + |x|)⁻¹
  have hnorm := congrArg (fun f : L2R => ‖f‖) h
  rw [LinearIsometry.norm_map, norm_smul] at hnorm
  have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hc : ‖c‖ = 1 := by
    apply (mul_right_cancel₀ hgnorm)
    simpa using hnorm.symm
  have hminus : (fun t => H (t - s)) =ᵐ[volume] H := by
    filter_upwards [translation_apply_ae s g, Lp.coeFn_smul c g] with t ht hsml
    have hpt := congrArg (fun f : L2R => f t) h
    rw [ht, hsml] at hpt
    have hpt' : g (t - s) = c * g t := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hpt
    dsimp [H]
    rw [hpt', norm_mul, hc]
    simp
  have hplus : (fun t => H (t + s)) =ᵐ[volume] H := by
    have hcomp := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp hminus
    filter_upwards [hcomp] with t ht
    change H ((t + s) - s) = H (t + s) at ht
    simpa using ht.symm
  have hperiod : ∀ n : ℕ, (fun t => H (t + (n : ℝ) * s)) =ᵐ[volume] H := by
    intro n
    induction n with
    | zero => simpa using (Filter.EventuallyEq.rfl : H =ᵐ[volume] H)
    | succ n ih =>
      have hshift := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp ih
      filter_upwards [hshift, hplus] with t ht₁ ht₂
      calc
        H (t + (↑(n + 1) : ℝ) * s) = H ((t + s) + (↑n : ℝ) * s) := by congr 1 <;> push_cast <;> ring
        _ = H (t + s) := ht₁
        _ = H t := ht₂
  have hInt : Integrable H volume := by
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hMeas : AEStronglyMeasurable H volume := by
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  have hψcont : Continuous ψ := by
    apply Continuous.inv₀ (continuous_const.add continuous_abs)
    intro x
    have hx : 0 < 1 + |x| := by linarith [abs_nonneg x]
    exact ne_of_gt hx
  have hψpos (x : ℝ) : 0 < ψ x := by
    dsimp [ψ]
    positivity
  have hψle (x : ℝ) : ψ x ≤ 1 := by
    dsimp [ψ]
    have hx : 1 ≤ 1 + |x| := by nlinarith [abs_nonneg x]
    exact (inv_le_one₀ (by positivity)).2 hx
  let F : ℕ → ℝ → ℝ := fun n t => H t * ψ (t - (n : ℝ) * s)
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    apply hMeas.mul
    exact (hψcont.comp (continuous_id.sub (continuous_const.mul continuous_const))).aestronglyMeasurable
  have hFbound (n : ℕ) : ∀ᵐ t ∂volume, ‖F n t‖ ≤ H t := by
    filter_upwards [] with t
    change |H t * ψ (t - (n : ℝ) * s)| ≤ H t
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hψpos _)))]
    exact mul_le_of_le_one_right (sq_nonneg _) (hψle _)
  have hFint (n : ℕ) : Integrable (F n) volume := by
    apply hInt.mul_bdd
      ((hψcont.comp (continuous_id.sub (continuous_const.mul continuous_const))).aestronglyMeasurable)
    filter_upwards [] with t
    change ‖ψ (t - (n : ℝ) * s)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (hψpos _))]
    exact hψle _
  have hdecay (t : ℝ) : Tendsto (fun n : ℕ => ψ (t - (n : ℝ) * s)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlin : Tendsto (fun n : ℕ => (n : ℝ) * s) atTop atTop ∨
        Tendsto (fun n : ℕ => (n : ℝ) * s) atTop atBot := by
      by_cases hspos : 0 < s
      · exact Or.inl (hn.atTop_mul_const hspos)
      · exact Or.inr (hn.atTop_mul_const_of_neg (lt_of_le_of_ne (le_of_not_gt hspos) hs))
    have harg : Tendsto (fun n : ℕ => |t - (n : ℝ) * s|) atTop atTop := by
      rcases hlin with htop | hbot
      · exact tendsto_abs_atBot_atTop.comp
          (by
            simpa [sub_eq_add_neg] using
              tendsto_atBot_add_const_left atTop t (tendsto_neg_atTop_atBot.comp htop))
      · exact tendsto_abs_atTop_atTop.comp
          (by
            simpa [sub_eq_add_neg] using
              tendsto_atTop_add_const_left atTop t (tendsto_neg_atBot_atTop.comp hbot))
    have hden : Tendsto (fun n : ℕ => 1 + |t - (n : ℝ) * s|) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 harg
    simpa [ψ, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun n => F n t) atTop (𝓝 0) := by
    filter_upwards [] with t
    simpa [F] using (tendsto_const_nhds.mul (hdecay t))
  have hInt_lim : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence H hFmeas hInt hFbound hF_lim
  have hconstant : ∀ n : ℕ, ∫ t, F n t = ∫ t, F 0 t := by
    intro n
    let d : ℝ := (n : ℝ) * s
    have hchange := (measurePreserving_add_right volume d).integral_comp
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding (F n)
    calc
      ∫ t, F n t = ∫ t, F n (t + d) := hchange.symm
      _ = ∫ t, F 0 t := by
        apply integral_congr_ae
        filter_upwards [hperiod n] with t ht
        dsimp [F, d, ψ]
        rw [show t + (n : ℝ) * s - (n : ℝ) * s = t by ring, ht]
        ring
  have hzeroInt : ∫ t, F 0 t = 0 := by
    have hconstLim : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 (∫ t, F 0 t)) := by
      simpa [hconstant] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ t, F 0 t) atTop (𝓝 (∫ t, F 0 t)))
    exact tendsto_nhds_unique hconstLim hInt_lim
  have hF0zero : F 0 =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (le_of_lt (hψpos _)))
      (hFint 0)).mp hzeroInt
  have hHzero : H =ᵐ[volume] 0 := by
    filter_upwards [hF0zero] with t ht
    have hmul : H t * ψ t = 0 := by simpa [F] using ht
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact False.elim ((ne_of_gt (hψpos t)) h)
  have hgzero : (g : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hHzero] with t ht
    have hnormsq : ‖g t‖ ^ 2 = 0 := by simpa [H] using ht
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg (‖g t‖)]
  apply hg
  apply Lp.ext
  filter_upwards [hgzero] with t ht
  simpa using ht

private theorem w7_tfShift_time (s : ℝ) (g : L2R) :
    tfShift (s, 0) g = translation s g := by
  apply Lp.ext
  filter_upwards [tfShift_apply_ae (s, 0) g, translation_apply_ae s g] with t ht htr
  rw [ht, htr]
  simp [e]

private def w7_q4 (s a b : ℝ) : Fin 4 → ℝ × ℝ := fun i =>
  if i.val = 0 then (0, 0) else if i.val = 1 then (0, 1) else
    if i.val = 2 then (s, 0) else (a, b)

private def w7_q5 (a b : ℝ) : Fin 5 → ℝ × ℝ :=
  ![(0, 0), (0, 1), (0, -1), (a, b), (a, -b)]

private theorem w7_q4_injective (s a b : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (w7_q4 s a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [w7_q4]

private theorem w7_q5_injective (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (w7_q5 a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [w7_q5, Prod.ext_iff] at hij ⊢ <;>
    first
    | exact absurd hij.1.symm ha
    | exact absurd hij.1 ha
    | exact absurd hij.2.symm hb
    | exact absurd hij.2 hb
    | (exfalso; linarith)
    | (exfalso; apply hb; linarith)
    | skip

private theorem w7_sum5 (a b : ℝ) (d : Fin 5 → ℂ) (g : L2R) :
    ∑ i : Fin 5, d i • tfShift (w7_q5 a b i) g =
      d 0 • tfShift (0, 0) g + d 1 • tfShift (0, 1) g + d 2 • tfShift (0, -1) g +
        d 3 • tfShift (a, b) g + d 4 • tfShift (a, -b) g := by
  simp [Fin.sum_univ_five, w7_q5]

private theorem w7_sum4 (s a b : ℝ) (d : Fin 4 → ℂ) (g : L2R) :
    ∑ i : Fin 4, d i • tfShift (w7_q4 s a b i) g =
      d 0 • tfShift (0, 0) g + d 1 • tfShift (0, 1) g + d 2 • tfShift (s, 0) g +
        d 3 • tfShift (a, b) g := by
  simp [Fin.sum_univ_four, w7_q4]

private theorem w7_corB_five_li
    (h31 : ∀ (a b : ℝ), a * b ≠ 0 → ∀ (g : L2R), g ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥({(0, 0), (0, 1), (0, -1), (a, b), (a, -b)} : Finset (ℝ × ℝ)) =>
          tfShift (z : ℝ × ℝ) g))
    (a b : ℝ) (hab : a * b ≠ 0) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 5 => tfShift (w7_q5 a b i) g) := by
  have ha : a ≠ 0 := by intro h; apply hab; simp [h]
  have hb : b ≠ 0 := by intro h; apply hab; simp [h]
  let pts : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (0, -1), (a, b), (a, -b)}
  let p : Fin 5 → ↥pts := fun i => ⟨w7_q5 a b i, by
    fin_cases i <;> simp [w7_q5, pts]⟩
  have hp : Function.Injective p := by
    intro i j hij
    exact w7_q5_injective a b ha hb (congrArg Subtype.val hij)
  exact (h31 a b hab g hg).comp p hp

theorem corB_of_thm31
    (h31 : ∀ (a b : ℝ), a * b ≠ 0 → ∀ (g : L2R), g ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥({(0, 0), (0, 1), (0, -1), (a, b), (a, -b)} : Finset (ℝ × ℝ)) =>
          tfShift (z : ℝ × ℝ) g))
    (g : L2R) (hg : g ≠ 0) (hreal : ∀ᵐ t ∂volume, (g t).im = 0)
    (s a b : ℝ) (habs : a * b * s ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (s, 0), (a, b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) := by
  have hs : s ≠ 0 := by intro h; apply habs; simp [h]
  have ha : a ≠ 0 := by intro h; apply habs; simp [h]
  have hb : b ≠ 0 := by intro h; apply habs; simp [h]
  have hfive := w7_corB_five_li h31 a b (by exact mul_ne_zero ha hb) g hg
  let q := w7_q4 s a b
  have hqinj := w7_q4_injective s a b hs ha hb
  let pts : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (s, 0), (a, b)}
  let p : Fin 4 → ↥pts := fun i => ⟨q i, by
    fin_cases i <;> simp [q, w7_q4, pts]⟩
  have hp : Function.Bijective p := by
    constructor
    · intro i j hij
      exact hqinj (congrArg Subtype.val hij)
    · intro z
      have hz := z.property
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h0 | h1 | hs' | ha'
      · refine ⟨0, ?_⟩
        apply Subtype.ext
        change q 0 = z.val
        rw [h0]
        simp [q, w7_q4]
      · refine ⟨1, ?_⟩
        apply Subtype.ext
        change q 1 = z.val
        rw [h1]
        simp [q, w7_q4]
      · refine ⟨2, ?_⟩
        apply Subtype.ext
        change q 2 = z.val
        rw [hs']
        simp [q, w7_q4]
      · refine ⟨3, ?_⟩
        apply Subtype.ext
        change q 3 = z.val
        rw [ha']
        simp [q, w7_q4]
  let e4 : Fin 4 ≃ ↥pts := Equiv.ofBijective p hp
  have hFour : LinearIndependent ℂ (fun i : Fin 4 => tfShift (q i) g) := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff hsum
    have hrel : coeff 0 • tfShift (0, 0) g + coeff 1 • tfShift (0, 1) g +
        coeff 2 • tfShift (s, 0) g + coeff 3 • tfShift (a, b) g = 0 := by
      rw [← w7_sum4 s a b coeff g]
      exact hsum
    by_cases hgamm : coeff 2 = 0
    · let d : Fin 5 → ℂ := ![coeff 0, coeff 1, 0, coeff 3, 0]
      have hsum5 : ∑ i : Fin 5, d i • tfShift (w7_q5 a b i) g = 0 := by
        rw [w7_sum5]
        have hrel' := hrel
        rw [hgamm] at hrel'
        simpa [d] using hrel'
      have hd := (Fintype.linearIndependent_iff.mp hfive) d hsum5
      intro i
      fin_cases i
      · simpa [d] using hd 0
      · simpa [d] using hd 1
      · exact hgamm
      · simpa [d] using hd 3
    · let x0 : ℂ := -coeff 0 / coeff 2
      let x1 : ℂ := -coeff 1 / coeff 2
      let x3 : ℂ := -coeff 3 / coeff 2
      have hsol : translation s g = x0 • tfShift (0, 0) g +
          x1 • tfShift (0, 1) g + x3 • tfShift (a, b) g := by
        have htmp : coeff 2 • tfShift (s, 0) g =
            -(coeff 0 • tfShift (0, 0) g + coeff 1 • tfShift (0, 1) g +
              coeff 3 • tfShift (a, b) g) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← hrel]
          abel
        have hscale0 : coeff 2 * x0 = -coeff 0 := by
          dsimp [x0]
          field_simp
        have hscale1 : coeff 2 * x1 = -coeff 1 := by
          dsimp [x1]
          field_simp
        have hscale3 : coeff 2 * x3 = -coeff 3 := by
          dsimp [x3]
          field_simp
        have hscaled : coeff 2 • (x0 • tfShift (0, 0) g + x1 • tfShift (0, 1) g +
            x3 • tfShift (a, b) g) =
            -(coeff 0 • tfShift (0, 0) g + coeff 1 • tfShift (0, 1) g +
              coeff 3 • tfShift (a, b) g) := by
          calc
            _ = (coeff 2 * x0) • tfShift (0, 0) g + (coeff 2 * x1) • tfShift (0, 1) g +
                (coeff 2 * x3) • tfShift (a, b) g := by simp [smul_add, smul_smul]
            _ = _ := by rw [hscale0, hscale1, hscale3]; module
        have heq : coeff 2 • tfShift (s, 0) g =
            coeff 2 • (x0 • tfShift (0, 0) g + x1 • tfShift (0, 1) g +
              x3 • tfShift (a, b) g) := htmp.trans hscaled.symm
        have hinj := smul_right_injective (R := ℂ) (M := L2R) hgamm
        calc
          translation s g = tfShift (s, 0) g := (w7_tfShift_time s g).symm
          _ = x0 • tfShift (0, 0) g + x1 • tfShift (0, 1) g + x3 • tfShift (a, b) g :=
            hinj heq
      have hrealStar := w7_star_real g hreal
      have htransStar : star (translation s g) = translation s g := by
        calc
          star (translation s g) = star (tfShift (s, 0) g) := by rw [w7_tfShift_time]
          _ = tfShift (s, 0) g := by rw [w7_star_tfShift, hrealStar]; simp
          _ = translation s g := w7_tfShift_time s g
      have hsolStar : translation s g = star x0 • tfShift (0, 0) g +
          star x1 • tfShift (0, -1) g + star x3 • tfShift (a, -b) g := by
        have h1 : star (translation s g) = star (x0 • tfShift (0, 0) g +
            x1 • tfShift (0, 1) g + x3 • tfShift (a, b) g) := congrArg star hsol
        rw [htransStar] at h1
        rw [w7_star_add, w7_star_add, w7_star_smul, w7_star_smul, w7_star_smul, w7_star_tfShift, w7_star_tfShift, w7_star_tfShift, hrealStar] at h1
        simpa using h1
      have hdiff : (x0 - star x0) • tfShift (0, 0) g + x1 • tfShift (0, 1) g +
          (-star x1) • tfShift (0, -1) g + x3 • tfShift (a, b) g +
          (-star x3) • tfShift (a, -b) g = 0 := by
        calc
          _ = (x0 • tfShift (0, 0) g + x1 • tfShift (0, 1) g +
              x3 • tfShift (a, b) g) -
              (star x0 • tfShift (0, 0) g + star x1 • tfShift (0, -1) g +
                star x3 • tfShift (a, -b) g) := by module
          _ = translation s g - translation s g := by rw [← hsol, ← hsolStar]
          _ = 0 := sub_self _
      let d : Fin 5 → ℂ := ![x0 - star x0, x1, -star x1, x3, -star x3]
      have hsum5 : ∑ i : Fin 5, d i • tfShift (w7_q5 a b i) g = 0 := by
        rw [w7_sum5]
        simpa [d] using hdiff
      have hd := (Fintype.linearIndependent_iff.mp hfive) d hsum5
      have hx1 : x1 = 0 := by simpa [d] using hd 1
      have hx3 : x3 = 0 := by simpa [d] using hd 3
      have heigen : translation s g = x0 • g := by
        simpa [hx1, hx3, tfShift_zero] using hsol
      exact (w7_translation_eigen_false g hg s hs x0 heigen).elim
  have hTarget : LinearIndependent ℂ
      (fun z : ↥pts => tfShift (z : ℝ × ℝ) g) := by
    have hcomp := hFour.comp e4.symm e4.symm.injective
    have hval : ∀ z : ↥pts, q (e4.symm z) = z.val := by
      intro z
      exact congrArg Subtype.val (e4.apply_symm_apply z)
    convert hcomp using 1
    funext z
    change tfShift (z : ℝ × ℝ) g = tfShift (q (e4.symm z)) g
    rw [← hval z]
  simpa only [pts] using hTarget

end HRTSym

end

end
