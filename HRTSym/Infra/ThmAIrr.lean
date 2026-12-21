module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.ExpPoly
public import HRTSym.Infra.Orbit
public import HRTSym.Infra.ContFrac
public import HRTSym.Frozen.Lemma41
public import HRTSym.Infra.DecaySet
public import HRTSym.Infra.Selection
import all HRTSym.Infra.ExpPoly
import all HRTSym.Infra.ContFrac

/-!
# Theorem A, irrational `α`: algebraic and orbit infrastructure (packet TA1)
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace HRTSym

lemma ta1_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ta1_e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma ta1_expsum {ι : Type*} [DecidableEq ι] (I : Finset ι) (ν : ι → ℝ)
    (hν : Function.Injective ν) (b : ι → ℂ) (i₀ : ι) (hi₀ : i₀ ∈ I) (hb : b i₀ ≠ 0) :
    (∃ t : ℝ, ∑ i ∈ I, b i * e (ν i * t) ≠ 0) ∧
      volume {t : ℝ | ∑ i ∈ I, b i * e (ν i * t) = 0} = 0 := by
  classical
  let c : ℝ → ℂ := fun x => ∑ i ∈ I.filter (fun j => ν j = x), b i
  have hc : ∀ i ∈ I, c (ν i) = b i := by
    intro i hi
    have : I.filter (fun j => ν j = ν i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => hν h.2
      · rintro rfl; exact ⟨hi, rfl⟩
    simp [c, this]
  have hsum : ∀ t, expPoly (I.image ν) c t = ∑ i ∈ I, b i * e (ν i * t) := by
    intro t
    simp only [expPoly]
    rw [Finset.sum_image (fun x _ y _ h => hν h)]
    exact Finset.sum_congr rfl (fun i hi => by rw [hc i hi])
  have hnot : ∃ t, expPoly (I.image ν) c t ≠ 0 :=
    expPoly_ne_zero_of_coeff _ c (ν i₀) (Finset.mem_image_of_mem _ hi₀)
      (by rw [hc i₀ hi₀]; exact hb)
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hnot
    exact ⟨t, by rwa [← hsum]⟩
  · have := expPoly_zero_set_measure_zero _ c hnot
    simpa [hsum] using this

lemma ta1_P_facts (α : ℝ) (hα : α ≠ 0) (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∃ k ∈ F, c k ≠ 0) :
    (∃ t : ℝ, ∑ k ∈ F, c k * e ((k : ℝ) * α * t) ≠ 0) ∧
      volume {t : ℝ | ∑ k ∈ F, c k * e ((k : ℝ) * α * t) = 0} = 0 := by
  obtain ⟨k₀, hk₀, hck⟩ := hc
  exact ta1_expsum F (fun k : ℤ => (k : ℝ) * α)
    (fun a b h => by
      have := mul_right_cancel₀ hα h
      exact_mod_cast this) c k₀ hk₀ hck

lemma ta1_Q_facts (v : ℝ) (hv : 0 < v) (d₁ d₂ : ℂ) (hd₁ : d₁ ≠ 0) :
    (∃ t : ℝ, d₁ * e (v * t) + d₂ * e (-(v * t)) ≠ 0) ∧
      volume {t : ℝ | d₁ * e (v * t) + d₂ * e (-(v * t)) = 0} = 0 := by
  have hinj : Function.Injective (fun b : Bool => if b then v else -v) := by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢ <;> linarith
  have := ta1_expsum (Finset.univ : Finset Bool) (fun b : Bool => if b then v else -v) hinj
    (fun b => if b then d₁ else d₂) true (by simp) (by simpa using hd₁)
  simpa [Fintype.sum_bool, neg_mul] using this

lemma ta1_prod_bwd (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), f m = ∏ j ∈ Finset.range N, f (-1 - (j : ℤ)) := by
  refine Finset.prod_nbij' (fun m => (-1 - m).toNat) (fun j => -1 - (j : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp; omega
  · intro j hj; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

lemma ta1_prod_fwd (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (1 : ℤ) N, f m = ∏ j ∈ Finset.range N, f ((j : ℤ) + 1) := by
  refine Finset.prod_nbij' (fun m => (m - 1).toNat) (fun j => (j : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp; omega
  · intro j hj; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

lemma ta1_ratio_conv (Pn : ℝ → ℝ) (t₀ t₁ : ℝ) (N : ℕ) :
    (∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), Pn (t₁ + (m : ℝ))) /
        (∏ m ∈ Finset.Icc (1 : ℤ) N, Pn (t₀ + (m : ℝ))) =
      (∏ j ∈ Finset.range N, Pn (t₁ - 1 - (j : ℝ))) /
        (∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1))) := by
  rw [ta1_prod_bwd (fun m => Pn (t₁ + (m : ℝ))), ta1_prod_fwd (fun m => Pn (t₀ + (m : ℝ)))]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 1; push_cast; ring
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 1; push_cast; ring

/-- Case A core: periodic `Qn`. -/
lemma ta1_coreA (G Pn Qn : ℝ → ℝ) (t₀ : ℝ) (q k r : ℕ) (hq : 0 < q) (hr : r < q)
    (hrec : ∀ n : ℤ, Pn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ)) = Qn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ) - 1))
    (hP : ∀ n : ℤ, 0 < Pn (t₀ + (n : ℝ))) (hQ : ∀ n : ℤ, 0 < Qn (t₀ + (n : ℝ)))
    (hper : ∀ j : ℤ, Qn (t₀ + (j : ℝ) + (q : ℝ)) = Qn (t₀ + (j : ℝ)))
    (C₂ : ℝ)
    (hC : C₂ ≤ (∏ j ∈ Finset.range (k * q + r), Pn (t₀ - 1 - (j : ℝ))) /
      ∏ j ∈ Finset.range (k * q + r), Pn (t₀ + ((j : ℝ) + 1))) :
    (G (t₀ - 1)) ^ 2 * (((∏ j ∈ Finset.range (r + 1), Qn (t₀ + (j : ℝ))) /
        ∏ j ∈ Finset.range r, Qn (t₀ - 1 - (j : ℝ))) * (C₂ / Pn t₀)) ≤
      G (t₀ + ((k * q + r : ℕ) : ℝ)) * G (t₀ - ((k * q + r : ℕ) : ℝ) - 1) := by
  set N := k * q + r with hN
  have hf := w6_orbit_forward G Pn Qn t₀ hrec (fun n => (hP n).ne') N
  have hb := w6_orbit_backward G Pn Qn t₀ hrec (fun n => (hQ n).ne') N
  have hcancel := (w6_periodic_block_cancellation Qn t₀ q hq hper hQ k r hr).1
  rw [← hN] at hcancel
  have hB : (∏ j ∈ Finset.range (N + 1), Pn (t₀ + (j : ℝ))) =
      Pn t₀ * ∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1)) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp
  set A := ∏ j ∈ Finset.range (N + 1), Qn (t₀ + (j : ℝ))
  set D := ∏ j ∈ Finset.range N, Qn (t₀ - 1 - (j : ℝ))
  set Cb := ∏ j ∈ Finset.range N, Pn (t₀ - 1 - (j : ℝ))
  set Bt := ∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1))
  have hBtpos : 0 < Bt := Finset.prod_pos (fun j _ => by
    have := hP ((j : ℤ) + 1); push_cast at this
    simpa [add_assoc] using this)
  have hCbpos : 0 < Cb := Finset.prod_pos (fun j _ => by
    have := hP (-1 - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  have hP0 : 0 < Pn t₀ := by simpa using hP 0
  have hDpos : 0 < D := Finset.prod_pos (fun j _ => by
    have := hQ (-1 - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  rw [hB] at hf
  have hprod : G (t₀ + (N : ℝ)) * G (t₀ - (N : ℝ) - 1) =
      (G (t₀ - 1)) ^ 2 * ((A / D) * (Cb / (Pn t₀ * Bt))) := by
    rw [hf, hb]
    field_simp
  rw [hprod, hcancel]
  have hrat : C₂ / Pn t₀ ≤ Cb / (Pn t₀ * Bt) := by
    have h1 : C₂ ≤ Cb / Bt := hC
    rw [div_le_div_iff₀ hP0 (mul_pos hP0 hBtpos)]
    rw [le_div_iff₀ hBtpos] at h1
    nlinarith
  have hRpos : 0 < (∏ j ∈ Finset.range (r + 1), Qn (t₀ + (j : ℝ))) /
      ∏ j ∈ Finset.range r, Qn (t₀ - 1 - (j : ℝ)) := by
    apply div_pos
    · exact Finset.prod_pos (fun j _ => by simpa using hQ (j : ℤ))
    · exact Finset.prod_pos (fun j _ => by
        have := hQ (-1 - (j : ℤ)); push_cast at this
        simpa [sub_eq_add_neg, add_assoc] using this)
  gcongr

/-- Case B core: conjugate pairing. -/
lemma ta1_coreB (G Pn Qn : ℝ → ℝ) (t₀ t₁ : ℝ) (m N : ℕ) (hmN : m ≤ N) (Bd : ℝ)
    (hBd : 0 < Bd) (hG : ∀ t, 0 ≤ G t)
    (hrec0 : ∀ n : ℤ, Pn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ)) = Qn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ) - 1))
    (hrec1 : ∀ n : ℤ, Pn (t₁ + (n : ℝ)) * G (t₁ + (n : ℝ)) = Qn (t₁ + (n : ℝ)) * G (t₁ + (n : ℝ) - 1))
    (hP0 : ∀ n : ℤ, 0 < Pn (t₀ + (n : ℝ))) (hP1 : ∀ n : ℤ, 0 < Pn (t₁ + (n : ℝ)))
    (hQ1 : ∀ n : ℤ, 0 < Qn (t₁ + (n : ℝ)))
    (hconj : ∀ j : ℤ, Qn (t₁ + (m : ℝ) - (j : ℝ)) = Qn (t₀ + (j : ℝ)))
    (hbd : ∀ t, Pn t ≤ Bd) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hC : C₂ ≤ (∏ j ∈ Finset.range N, Pn (t₁ - 1 - (j : ℝ))) /
      ∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1))) :
    G (t₀ - 1) * G (t₁ - 1) * (∏ j ∈ Finset.range (m + 1), Qn (t₁ + (m : ℝ) - (j : ℝ))) *
        (C₂ / (Bd ^ m * Pn t₀)) ≤
      G (t₀ + (N : ℝ)) * G (t₁ - ((N - m : ℕ) : ℝ) - 1) := by
  have hf := w6_orbit_forward G Pn Qn t₀ hrec0 (fun n => (hP0 n).ne') N
  have hb := w6_orbit_backward G Pn Qn t₁ hrec1 (fun n => (hQ1 n).ne') (N - m)
  set A := ∏ j ∈ Finset.range (N + 1), Qn (t₀ + (j : ℝ)) with hAdef
  set B := ∏ j ∈ Finset.range (N + 1), Pn (t₀ + (j : ℝ)) with hBdef
  set Dm := ∏ j ∈ Finset.range (N - m), Qn (t₁ - 1 - (j : ℝ)) with hDm
  set Cm := ∏ j ∈ Finset.range (N - m), Pn (t₁ - 1 - (j : ℝ)) with hCm
  set K' := ∏ j ∈ Finset.range (m + 1), Qn (t₁ + (m : ℝ) - (j : ℝ)) with hK'
  have hAeq : A = K' * Dm := by
    have h1 : A = ∏ j ∈ Finset.range (N + 1), Qn (t₁ + (m : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have := hconj (j : ℤ)
      simpa using this.symm
    rw [h1]
    have hsplit : N + 1 = (m + 1) + (N - m) := by omega
    rw [hsplit, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 1; push_cast; ring
  have hKpos : 0 < K' := Finset.prod_pos (fun j _ => by
    have := hQ1 ((m : ℤ) - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  have hDmpos : 0 < Dm := Finset.prod_pos (fun j _ => by
    have := hQ1 (-1 - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  have hCmpos : 0 < Cm := Finset.prod_pos (fun j _ => by
    have := hP1 (-1 - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  have hP0' : 0 < Pn t₀ := by simpa using hP0 0
  have hBt : B = Pn t₀ * ∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1)) := by
    rw [hBdef, Finset.prod_range_succ', mul_comm]
    simp
  set Bt := ∏ j ∈ Finset.range N, Pn (t₀ + ((j : ℝ) + 1)) with hBtdef
  have hBtpos : 0 < Bt := Finset.prod_pos (fun j _ => by
    have := hP0 ((j : ℤ) + 1); push_cast at this
    simpa [add_assoc] using this)
  have hBpos : 0 < B := by rw [hBt]; positivity
  -- full product splits
  set Cf := ∏ j ∈ Finset.range N, Pn (t₁ - 1 - (j : ℝ)) with hCf
  set Y := ∏ j ∈ Finset.range m, Pn (t₁ - 1 - (((N - m : ℕ) : ℝ) + (j : ℝ))) with hY
  have hCfeq : Cf = Cm * Y := by
    have hr : Finset.range N = Finset.range ((N - m) + m) := by rw [Nat.sub_add_cancel hmN]
    rw [hCf, hr, Finset.prod_range_add]
    rw [hCm, hY]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    push_cast; rfl
  have hYt : ∀ j : ℕ, 0 < Pn (t₁ - 1 - (((N - m : ℕ) : ℝ) + (j : ℝ))) := by
    intro j
    have := hP1 (-1 - ((N - m : ℕ) : ℤ) - (j : ℤ)); push_cast at this
    have h2 : t₁ - 1 - (((N - m : ℕ) : ℝ) + (j : ℝ)) =
        t₁ + (-1 - ((N - m : ℕ) : ℝ) - (j : ℝ)) := by ring
    rw [h2]; exact this
  have hYpos : 0 < Y := Finset.prod_pos (fun j _ => hYt j)
  have hYle : Y ≤ Bd ^ m := by
    rw [hY]
    calc ∏ j ∈ Finset.range m, Pn (t₁ - 1 - (((N - m : ℕ) : ℝ) + (j : ℝ))) ≤ ∏ j ∈ Finset.range m, Bd :=
          Finset.prod_le_prod₀ (fun j _ => (hYt j).le) (fun j _ => hbd _)
      _ = Bd ^ m := by simp
  have hprod : G (t₀ + (N : ℝ)) * G (t₁ - ((N - m : ℕ) : ℝ) - 1) =
      G (t₀ - 1) * G (t₁ - 1) * K' * (Cm / B) := by
    rw [hf, hb, hAeq]
    field_simp
  rw [hprod]
  have hrat : C₂ / (Bd ^ m * Pn t₀) ≤ Cm / B := by
    have h1 : C₂ ≤ Cf / Bt := hC
    rw [le_div_iff₀ hBtpos] at h1
    rw [div_le_div_iff₀ (by positivity) hBpos, hBt, hCfeq] at *
    have hBdm : 0 < Bd ^ m := by positivity
    have h3 : C₂ * Bt ≤ Cm * Bd ^ m := by
      calc C₂ * Bt ≤ Cm * Y := h1
        _ ≤ Cm * Bd ^ m := by gcongr
    calc C₂ * (Pn t₀ * Bt) = Pn t₀ * (C₂ * Bt) := by ring
      _ ≤ Pn t₀ * (Cm * Bd ^ m) := by gcongr
      _ = Cm * (Bd ^ m * Pn t₀) := by ring
  have hG0 := hG (t₀ - 1)
  have hG1 := hG (t₁ - 1)
  calc G (t₀ - 1) * G (t₁ - 1) * K' * (C₂ / (Bd ^ m * Pn t₀))
      ≤ G (t₀ - 1) * G (t₁ - 1) * K' * (Cm / B) := by
        gcongr
    _ = _ := rfl

lemma ta1_conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- The conjugation parameters: `τ M = (M - arg(d₁ conj d₂)/π)/(2v)`. -/
@[expose] def ta1tau (v : ℝ) (d₁ d₂ : ℂ) (M : ℤ) : ℝ :=
  ((M : ℝ) - Complex.arg (d₁ * (starRingEnd ℂ) d₂) / Real.pi) / (2 * v)

lemma ta1_conj_polar (w : ℂ) :
    (starRingEnd ℂ) w = (‖w‖ : ℂ) * Complex.exp (-(Complex.arg w * Complex.I)) := by
  have hwdef : w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs => rw [hwdef]
  rw [map_mul, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

lemma ta1_key_rel (v : ℝ) (hv : 0 < v) (d₁ d₂ : ℂ) (M : ℤ) :
    (d₁ * (starRingEnd ℂ) d₂) * e (2 * v * ta1tau v d₁ d₂ M) =
      (starRingEnd ℂ) (d₁ * (starRingEnd ℂ) d₂) := by
  set w := d₁ * (starRingEnd ℂ) d₂ with hw
  have h2v : 2 * v * ta1tau v d₁ d₂ M = (M : ℝ) + (-(Complex.arg w / Real.pi)) := by
    unfold ta1tau
    field_simp
    ring
  rw [h2v, ta1_e_add, ta1_e_int, one_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp : e (-(Complex.arg w / Real.pi)) = Complex.exp (-(2 * (Complex.arg w : ℂ) * Complex.I)) := by
    unfold e
    congr 1
    push_cast
    field_simp
  rw [hexp]
  have hwdef : w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hconj : (starRingEnd ℂ) w = (‖w‖ : ℂ) * Complex.exp (-(Complex.arg w * Complex.I)) :=
    ta1_conj_polar w
  rw [hconj]
  rw [show w * Complex.exp (-(2 * (Complex.arg w : ℂ) * Complex.I)) =
      ((‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I)) *
        Complex.exp (-(2 * (Complex.arg w : ℂ) * Complex.I)) from by rw [← hwdef]]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma ta1_Q_conj (v : ℝ) (hv : 0 < v) (d₁ d₂ : ℂ) (hd₁ : d₁ ≠ 0) (M : ℤ) (s s' : ℝ)
    (hss : s + s' = ta1tau v d₁ d₂ M) :
    ‖d₁ * e (v * s') + d₂ * e (-(v * s'))‖ = ‖d₁ * e (v * s) + d₂ * e (-(v * s))‖ := by
  set τ := ta1tau v d₁ d₂ M with hτ
  have hkey := ta1_key_rel v hv d₁ d₂ M
  rw [← hτ] at hkey
  set a := e (v * τ) with ha
  set a' := e (-(v * τ)) with ha'
  have haa : a * a' = 1 := by
    rw [ha, ha', ← ta1_e_add]; simp [e]
  have h2 : e (2 * v * τ) = a * a := by
    rw [ha, ← ta1_e_add]; congr 1; ring
  rw [h2] at hkey
  have hs' : s' = τ - s := by linarith
  have e1 : e (v * s') = a * e (-(v * s)) := by
    rw [ha, ← ta1_e_add]; congr 1; rw [hs']; ring
  have e2 : e (-(v * s')) = a' * e (v * s) := by
    rw [ha', ← ta1_e_add]; congr 1; rw [hs']; ring
  have c1 : (starRingEnd ℂ) (e (v * s)) = e (-(v * s)) := ta1_conj_e _
  have c2 : (starRingEnd ℂ) (e (-(v * s))) = e (v * s) := by
    rw [ta1_conj_e, neg_neg]
  have hcd : (starRingEnd ℂ) (d₁ * (starRingEnd ℂ) d₂) = (starRingEnd ℂ) d₁ * d₂ := by
    simp
  rw [hcd] at hkey
  have hrel : (starRingEnd ℂ) d₁ * (d₂ * a') = (d₁ * a) * (starRingEnd ℂ) d₂ := by
    linear_combination (-a') * hkey + (d₁ * (starRingEnd ℂ) d₂ * a) * haa
  have hid : (starRingEnd ℂ) d₁ * (d₁ * e (v * s') + d₂ * e (-(v * s'))) =
      (d₁ * a) * (starRingEnd ℂ) (d₁ * e (v * s) + d₂ * e (-(v * s))) := by
    rw [e1, e2, map_add, map_mul, map_mul, c1, c2]
    linear_combination (e (v * s)) * hrel
  have hn := congrArg norm hid
  have hna : ‖a‖ = 1 := norm_e _
  simp only [norm_mul, Complex.norm_conj, hna, mul_one] at hn
  have hd : ‖d₁‖ ≠ 0 := norm_ne_zero_iff.mpr hd₁
  exact mul_left_cancel₀ hd hn

/-- `P(t) = e(-βαt) Σ_{k∈F} c_k e(kαt)`. -/
@[expose] def ta1P (α β : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)

/-- `Q(t) = d₁ e(vt) + d₂ e(-vt)`. -/
@[expose] def ta1Q (v : ℝ) (d₁ d₂ : ℂ) (t : ℝ) : ℂ := d₁ * e (v * t) + d₂ * e (-(v * t))

lemma ta1_norm_P (α β : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) (n : ℕ)
    (hF : ∀ k ∈ F, k ∈ Finset.Icc (-(n : ℤ)) n) (t : ℝ) :
    ‖ta1P α β F c t‖ =
      ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, (if j ∈ F then c j else 0) * e ((j : ℝ) * α * t)‖ := by
  unfold ta1P
  rw [norm_mul, norm_e, one_mul]
  congr 1
  rw [← Finset.sum_subset hF (f := fun j => (if j ∈ F then c j else 0) * e ((j : ℝ) * α * t))]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    simp [hk]
  · intro j _ hj
    simp [hj]

lemma ta1_norm_P_le (α β : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    ‖ta1P α β F c t‖ ≤ ∑ k ∈ F, ‖c k‖ := by
  unfold ta1P
  rw [norm_mul, norm_e, one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_mul, norm_e, mul_one]

lemma ta1_L41 (α β : ℝ) (hα : 0 < α) (hirr : Irrational α) (F : Finset ℤ) (c : ℤ → ℂ)
    (hc : ∃ k ∈ F, c k ≠ 0) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (I : Set ℕ) (C₂ : ℝ), I.Infinite ∧ 0 < C₂ ∧ ∀ k ∈ I, 100 < N α k ∧
      ∃ Pset : Set ℝ, Pset ⊆ Set.Icc (0 : ℝ) 1 ∧ MeasurableSet Pset ∧
        ENNReal.ofReal (1 - ε) ≤ volume Pset ∧
        ∀ t₀ ∈ Pset, ∀ t₁ ∈ Pset,
          C₂ ≤ (∏ j ∈ Finset.range (N α k), ‖ta1P α β F c (t₁ - 1 - (j : ℝ))‖) /
            ∏ j ∈ Finset.range (N α k), ‖ta1P α β F c (t₀ + ((j : ℝ) + 1))‖ := by
  classical
  set n : ℕ := F.sup Int.natAbs + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hFn : ∀ k ∈ F, k ∈ Finset.Icc (-(n : ℤ)) n := by
    intro k hk
    have : k.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hk
    simp only [Finset.mem_Icc]
    omega
  set c' : ℤ → ℂ := fun j => if j ∈ F then c j else 0 with hc'
  have hP : ∃ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c' k * e ((k : ℝ) * α * t) ≠ 0 := by
    obtain ⟨t, ht⟩ := (ta1_P_facts α hα.ne' F c hc).1
    refine ⟨t, ?_⟩
    have : ∑ k ∈ F, c k * e ((k : ℝ) * α * t) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c' k * e ((k : ℝ) * α * t) := by
      rw [← Finset.sum_subset hFn (f := fun j => c' j * e ((j : ℝ) * α * t))]
      · exact Finset.sum_congr rfl (fun k hk => by simp [c', hk])
      · intro j _ hj
        simp [c', hj]
    rwa [← this]
  obtain ⟨E, D, hEinf, hE⟩ := exists_infinite_E α hirr
  have hE' : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den) := hE
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ :=
    lemma41 α hα hirr n hn1 c' hP E D hE' ε hε0 hε1
  have hfin : {k : ℕ | (α.convergent k).den ≤ 100}.Finite := by
    have ht := Filter.tendsto_atTop.1 (w3_N_tendsto_atTop hirr) 101
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ht
    refine (Finset.range K).finite_toSet.subset (fun k hk => ?_)
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hkK
    have := hK k (not_lt.mp hkK)
    have h2 : ((α.convergent k).den : ℝ) ≤ 100 := by exact_mod_cast hk
    have h3 : (N α k : ℝ) = ((α.convergent k).den : ℝ) := rfl
    linarith
  refine ⟨{k | k ∈ E ∧ 100 < (α.convergent k).den}, C₂, ?_, hC₂, ?_⟩
  · refine (hEinf.diff hfin).mono (fun k hk => ?_)
    exact ⟨hk.1, by simpa using hk.2⟩
  · intro k hk
    refine ⟨hk.2, ?_⟩
    obtain ⟨Pset, hPs, hPm, hPv, hPr⟩ := hmain k hk.1 hk.2
    refine ⟨Pset, hPs, hPm, hPv, fun t₀ ht₀ t₁ ht₁ => ?_⟩
    have h1 := (hPr t₀ ht₀ t₁ ht₁).1
    have h2 := ta1_ratio_conv (fun t => ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c' j * e ((j : ℝ) * α * t)‖)
      t₀ t₁ (N α k)
    simp only [ta1_norm_P α β F c n hFn]
    exact h1.trans (le_of_eq h2)

lemma ta1_exists_large (α : ℝ) (hirr : Irrational α) (J : Set ℕ) (hJ : J.Infinite) (M : ℕ) :
    ∃ k ∈ J, M ≤ N α k := by
  have ht := Filter.tendsto_atTop.1 (w3_N_tendsto_atTop hirr) (M : ℝ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ht
  obtain ⟨k, hkJ, hkK⟩ := hJ.exists_gt K
  exact ⟨k, hkJ, by exact_mod_cast hK k hkK.le⟩

lemma ta1_inter_lb (S P : Set ℝ) (hS : S ⊆ Set.Icc (0 : ℝ) 1) (hP : P ⊆ Set.Icc (0 : ℝ) 1)
    (hPm : MeasurableSet P) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hv : ENNReal.ofReal (1 - ε) ≤ volume P) :
    volume S - ENNReal.ofReal ε ≤ volume (S ∩ P) := by
  rw [tsub_le_iff_right]
  have h1 : volume S ≤ volume (S ∩ P) + volume (S \ P) := by
    calc volume S = volume (S ∩ P ∪ S \ P) := by rw [Set.inter_union_diff]
      _ ≤ _ := measure_union_le _ _
  have h2 : volume (S \ P) ≤ ENNReal.ofReal ε := by
    calc volume (S \ P) ≤ volume (Set.Icc (0 : ℝ) 1 \ P) :=
          measure_mono (Set.diff_subset_diff_left hS)
      _ = volume (Set.Icc (0 : ℝ) 1) - volume P :=
          measure_diff hP hPm.nullMeasurableSet
            (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hP))
      _ ≤ 1 - ENNReal.ofReal (1 - ε) := by
          rw [Real.volume_Icc]; simp only [sub_zero, ENNReal.ofReal_one]
          exact tsub_le_tsub_left hv _
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
          congr 1; ring
  exact h1.trans (by gcongr)

lemma ta1_ne_zero_e (x : ℝ) : e x ≠ 0 := by
  intro h
  have := norm_e x
  rw [h] at this
  simp at this

lemma ta1_setup (α v β : ℝ) (hα : 0 < α) (hv : 0 < v) (F : Finset ℤ) (c : ℤ → ℂ)
    (d₁ d₂ : ℂ) (g : ℝ → ℂ) (hg : MemLp g 2 volume) (hg0 : ¬ (g =ᵐ[volume] 0))
    (hd₁ : d₁ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0)
    (hrel : ∀ᵐ t ∂volume, g t * (e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) :
    ∃ S : Set ℝ, S ⊆ Set.Icc (0 : ℝ) 1 ∧ MeasurableSet S ∧ 0 < volume S ∧
      (∀ t ∈ S, ∀ n : ℤ,
        ‖ta1P α β F c (t + n)‖ * ‖g (t + n)‖ = ‖ta1Q v d₁ d₂ (t + n)‖ * ‖g (t + n - 1)‖ ∧
        g (t + n) ≠ 0 ∧ ta1P α β F c (t + n) ≠ 0 ∧ ta1Q v d₁ d₂ (t + n) ≠ 0) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ N : ℤ, (M : ℤ) ≤ |N| → ∀ t ∈ S, ‖g (t + N)‖ < ε) := by
  have hPz : volume {t : ℝ | ta1P α β F c t = 0} = 0 := by
    have := (ta1_P_facts α hα.ne' F c hc).2
    convert this using 2
    ext t
    simp [ta1P, ta1_ne_zero_e]
  have hQz : volume {t : ℝ | ta1Q v d₁ d₂ t = 0} = 0 := (ta1_Q_facts v hv d₁ d₂ hd₁).2
  obtain ⟨S, hS1, hSm, hSp, hSr, hSd⟩ := decaySet_exists g (ta1P α β F c) (ta1Q v d₁ d₂) hg hg0
    hPz hQz hrel
  refine ⟨S, hS1, hSm, hSp, fun t ht n => ?_, hSd⟩
  obtain ⟨h1, h2, h3, h4⟩ := hSr t ht n
  refine ⟨?_, h2, h3, h4⟩
  have := congrArg norm h1
  rw [norm_mul, norm_mul] at this
  linarith [this]

/-- Case A: `Q` periodic with period `q`. -/
theorem ta1_caseA (α v β : ℝ) (hα : 0 < α) (hv : 0 < v) (hirr : Irrational α)
    (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (g : ℝ → ℂ) (hg : MemLp g 2 volume)
    (hg0 : ¬ (g =ᵐ[volume] 0)) (hd₁ : d₁ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0)
    (q : ℕ) (hq : 0 < q) (hper : ∀ t : ℝ, ta1Q v d₁ d₂ (t + q) = ta1Q v d₁ d₂ t)
    (hrel : ∀ᵐ t ∂volume, g t * (e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) : False := by
  classical
  obtain ⟨S, hS1, hSm, hSp, hSr, hSd⟩ := ta1_setup α v β hα hv F c d₁ d₂ g hg hg0 hd₁ hc hrel
  have hSfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hS1)
  set ε : ℝ := min (1 / 4) ((volume S).toReal / 2) with hεdef
  have hvS : 0 < (volume S).toReal := ENNReal.toReal_pos hSp.ne' hSfin
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεS : ENNReal.ofReal ε < volume S := by
    calc ENNReal.ofReal ε ≤ ENNReal.ofReal ((volume S).toReal / 2) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ < ENNReal.ofReal (volume S).toReal := by
          apply (ENNReal.ofReal_lt_ofReal_iff hvS).2; linarith
      _ = volume S := ENNReal.ofReal_toReal hSfin
  obtain ⟨I, C₂, hIinf, hC₂, hIk⟩ := ta1_L41 α β hα hirr F c hc ε hε0 hε1
  choose! Pset hPsub hPm hPv hPr using fun k (hk : k ∈ I) => (hIk k hk).2
  set A : ℕ → Set ℝ := fun k => if k ∈ I then Pset k else ∅ with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k; by_cases hk : k ∈ I
    · simp [A, hk, hPm k hk]
    · simp [A, hk]
  set c₀ : ENNReal := volume S - ENNReal.ofReal ε with hc₀
  have hc₀pos : 0 < c₀ := tsub_pos_of_lt hεS
  have hmeas : ∀ k ∈ I, c₀ ≤ volume (S ∩ A k) := by
    intro k hk
    simp only [A, hk, if_true]
    exact ta1_inter_lb S (Pset k) hS1 (hPsub k hk) (hPm k hk) ε hε0.le (by linarith) (hPv k hk)
  obtain ⟨t₀, ht₀S, r, hr, hinf⟩ := w6_reverse_fatou_residue_selection S A I (fun k => N α k)
    q hq c₀ hSm hSfin hAm hIinf hc₀pos hmeas
  -- real-valued data at t₀
  have hdata := hSr t₀ ht₀S
  set G : ℝ → ℝ := fun t => ‖g t‖ with hG
  set Pn : ℝ → ℝ := fun t => ‖ta1P α β F c t‖ with hPn
  set Qn : ℝ → ℝ := fun t => ‖ta1Q v d₁ d₂ t‖ with hQn
  have hrec : ∀ n : ℤ, Pn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ)) =
      Qn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ) - 1) := fun n => (hdata n).1
  have hPpos : ∀ n : ℤ, 0 < Pn (t₀ + (n : ℝ)) := fun n => norm_pos_iff.mpr (hdata n).2.2.1
  have hQpos : ∀ n : ℤ, 0 < Qn (t₀ + (n : ℝ)) := fun n => norm_pos_iff.mpr (hdata n).2.2.2
  have hQper : ∀ j : ℤ, Qn (t₀ + (j : ℝ) + (q : ℝ)) = Qn (t₀ + (j : ℝ)) := by
    intro j
    simp only [hQn]
    rw [hper]
  have hG1 : 0 < G (t₀ - 1) := by
    have := (hdata (-1)).2.1
    simp only [hG]
    apply norm_pos_iff.mpr
    convert this using 2
    push_cast; ring
  set R : ℝ := (∏ j ∈ Finset.range (r + 1), Qn (t₀ + (j : ℝ))) /
        ∏ j ∈ Finset.range r, Qn (t₀ - 1 - (j : ℝ)) with hR
  have hRpos : 0 < R := by
    apply div_pos
    · exact Finset.prod_pos (fun j _ => by simpa using hQpos (j : ℤ))
    · exact Finset.prod_pos (fun j _ => by
        have := hQpos (-1 - (j : ℤ)); push_cast at this
        simpa [sub_eq_add_neg, add_assoc] using this)
  have hP0 : 0 < Pn t₀ := by simpa using hPpos 0
  set cstar : ℝ := (G (t₀ - 1)) ^ 2 * (R * (C₂ / Pn t₀)) with hcstar
  have hcstarpos : 0 < cstar := by positivity
  obtain ⟨M, hM⟩ := hSd (min 1 (cstar / 2)) (lt_min one_pos (by positivity))
  obtain ⟨k, hkJ, hkM⟩ := ta1_exists_large α hirr _ hinf M
  obtain ⟨hkI, hkA, hkr⟩ := hkJ
  have hkP : t₀ ∈ Pset k := by simpa [A, hkI] using hkA
  have hden := (hIk k hkI).1
  set Nk := N α k with hNk
  have hNkeq : Nk = (Nk / q) * q + r := by
    have := Nat.div_add_mod Nk q
    simp only [hkr] at this
    linarith [mul_comm q (Nk / q)]
  have hratio := hPr k hkI t₀ hkP t₀ hkP
  have hlow := ta1_coreA G Pn Qn t₀ q (Nk / q) r hq hr hrec hPpos hQpos hQper C₂
    (by rw [← hNkeq]; exact hratio)
  rw [← hNkeq] at hlow
  have hd1 := hM (Nk : ℤ) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hkM) t₀ ht₀S
  have hd2 := hM (-(Nk : ℤ) - 1) (by
    rw [abs_of_nonpos (by omega)]; push_cast; omega) t₀ ht₀S
  have e1 : g (t₀ + ((Nk : ℤ) : ℝ)) = g (t₀ + (Nk : ℝ)) := by simp
  have e2 : g (t₀ + ((-(Nk : ℤ) - 1 : ℤ) : ℝ)) = g (t₀ - (Nk : ℝ) - 1) := by
    congr 1; push_cast; ring
  rw [e1] at hd1
  rw [e2] at hd2
  have hg1 : G (t₀ + (Nk : ℝ)) < min 1 (cstar / 2) := hd1
  have hg2 : G (t₀ - (Nk : ℝ) - 1) < min 1 (cstar / 2) := hd2
  have hG0a : 0 ≤ G (t₀ + (Nk : ℝ)) := norm_nonneg _
  have hG0b : 0 ≤ G (t₀ - (Nk : ℝ) - 1) := norm_nonneg _
  have hprod : G (t₀ + (Nk : ℝ)) * G (t₀ - (Nk : ℝ) - 1) < cstar / 2 := by
    have hm1 := min_le_left 1 (cstar / 2)
    have hm2 := min_le_right 1 (cstar / 2)
    calc G (t₀ + (Nk : ℝ)) * G (t₀ - (Nk : ℝ) - 1)
        ≤ G (t₀ + (Nk : ℝ)) * 1 := by gcongr; linarith
      _ < min 1 (cstar / 2) := by rw [mul_one]; exact hg1
      _ ≤ cstar / 2 := hm2
  have : cstar ≤ G (t₀ + (Nk : ℝ)) * G (t₀ - (Nk : ℝ) - 1) := hlow
  linarith

/-- Case A for rational `v`. -/
theorem ta1_caseA_rat (α v β : ℝ) (hα : 0 < α) (hv : 0 < v) (hirr : Irrational α)
    (hvr : ¬ Irrational v)
    (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (g : ℝ → ℂ) (hg : MemLp g 2 volume)
    (hg0 : ¬ (g =ᵐ[volume] 0)) (hd₁ : d₁ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0)
    (hrel : ∀ᵐ t ∂volume, g t * (e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) : False := by
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = v := by simpa [Irrational] using hvr
  have hq : 0 < r.den := r.den_pos
  have hvq : v * (r.den : ℝ) = (r.num : ℝ) := by
    rw [← hr]
    have := Rat.mul_den_eq_num r
    exact_mod_cast this
  refine ta1_caseA α v β hα hv hirr F c d₁ d₂ g hg hg0 hd₁ hc r.den hq ?_ hrel
  intro t
  unfold ta1Q
  have h1 : e (v * (t + (r.den : ℝ))) = e (v * t) := by
    rw [show v * (t + (r.den : ℝ)) = v * t + ((r.num : ℤ) : ℝ) by rw [mul_add, hvq],
      ta1_e_add, ta1_e_int, mul_one]
  have h2 : e (-(v * (t + (r.den : ℝ)))) = e (-(v * t)) := by
    rw [show -(v * (t + (r.den : ℝ))) = -(v * t) + ((-r.num : ℤ) : ℝ) by
      push_cast; rw [mul_add, hvq]; ring,
      ta1_e_add, ta1_e_int, mul_one]
  rw [h1, h2]

end HRTSym

end

end
