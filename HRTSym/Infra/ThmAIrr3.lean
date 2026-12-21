module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.ThmAIrr
public import HRTSym.Infra.ThmAIrr2

/-!
# Theorem A, irrational `α`: conjugate-trick case and final assembly (packet TA1)
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace HRTSym

lemma ta1_compl_le (P : Set ℝ) (hP : P ⊆ Set.Icc (0 : ℝ) 1)
    (hPm : MeasurableSet P) (ε : ℝ) (hε1 : ε ≤ 1)
    (hv : ENNReal.ofReal (1 - ε) ≤ volume P) :
    volume (Set.Icc (0 : ℝ) 1 \ P) ≤ ENNReal.ofReal ε := by
  calc volume (Set.Icc (0 : ℝ) 1 \ P) = volume (Set.Icc (0 : ℝ) 1) - volume P :=
        measure_diff hP hPm.nullMeasurableSet
          (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hP))
    _ ≤ 1 - ENNReal.ofReal (1 - ε) := by
        rw [Real.volume_Icc]; simp only [sub_zero, ENNReal.ofReal_one]
        exact tsub_le_tsub_left hv _
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
        congr 1; ring

lemma ta1_good_lb (S P : Set ℝ) (τ : ℝ) (hS : S ⊆ Set.Icc (0 : ℝ) 1)
    (hP : P ⊆ Set.Icc (0 : ℝ) 1) (hPm : MeasurableSet P) (ε : ℝ) (hε1 : ε ≤ 1)
    (hv : ENNReal.ofReal (1 - ε) ≤ volume P) :
    volume (S ∩ (fun t => τ - t) ⁻¹' S) - ENNReal.ofReal ε - ENNReal.ofReal ε ≤
      volume ((S ∩ (fun t => τ - t) ⁻¹' S) ∩ (P ∩ (fun t => τ - t) ⁻¹' P)) := by
  set A₀ := S ∩ (fun t => τ - t) ⁻¹' S with hA₀
  set G := P ∩ (fun t => τ - t) ⁻¹' P with hG
  have hX := ta1_compl_le P hP hPm ε hε1 hv
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) τ
  have hXm : MeasurableSet (Set.Icc (0 : ℝ) 1 \ P) := measurableSet_Icc.diff hPm
  have hpre : volume ((fun t => τ - t) ⁻¹' (Set.Icc (0 : ℝ) 1 \ P)) ≤ ENNReal.ofReal ε := by
    rw [hmp.measure_preimage hXm.nullMeasurableSet]; exact hX
  have hsub : A₀ ⊆ (A₀ ∩ G) ∪ (Set.Icc (0 : ℝ) 1 \ P) ∪
      (fun t => τ - t) ⁻¹' (Set.Icc (0 : ℝ) 1 \ P) := by
    intro t ht
    by_cases h1 : t ∈ P
    · by_cases h2 : τ - t ∈ P
      · exact Or.inl (Or.inl ⟨ht, h1, h2⟩)
      · exact Or.inr ⟨hS ht.2, h2⟩
    · exact Or.inl (Or.inr ⟨hS ht.1, h1⟩)
  have hle : volume A₀ ≤ volume (A₀ ∩ G) + ENNReal.ofReal ε + ENNReal.ofReal ε := by
    calc volume A₀ ≤ volume ((A₀ ∩ G) ∪ (Set.Icc (0 : ℝ) 1 \ P) ∪
          (fun t => τ - t) ⁻¹' (Set.Icc (0 : ℝ) 1 \ P)) := measure_mono hsub
      _ ≤ volume ((A₀ ∩ G) ∪ (Set.Icc (0 : ℝ) 1 \ P)) +
          volume ((fun t => τ - t) ⁻¹' (Set.Icc (0 : ℝ) 1 \ P)) := measure_union_le _ _
      _ ≤ (volume (A₀ ∩ G) + volume (Set.Icc (0 : ℝ) 1 \ P)) +
          volume ((fun t => τ - t) ⁻¹' (Set.Icc (0 : ℝ) 1 \ P)) := by
          gcongr; exact measure_union_le _ _
      _ ≤ _ := by gcongr
  rw [tsub_le_iff_right, tsub_le_iff_right]
  exact hle

theorem ta1_caseB (α v β : ℝ) (hα : 0 < α) (hv : 0 < v) (hirr : Irrational α)
    (hvirr : Irrational v)
    (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (g : ℝ → ℂ) (hg : MemLp g 2 volume)
    (hg0 : ¬ (g =ᵐ[volume] 0)) (hd₁ : d₁ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0)
    (hrel : ∀ᵐ t ∂volume, g t * (e (-(β * α * t)) * ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) : False := by
  classical
  obtain ⟨S, hS1, hSm, hSp, hSr, hSd⟩ := ta1_setup α v β hα hv F c d₁ d₂ g hg hg0 hd₁ hc hrel
  -- the pair parameter
  set ω : ℝ := 1 / (2 * v) with hω
  have hω0 : 0 < ω := by positivity
  have hωirr : Irrational ω := by
    have h2 : Irrational (2 * v) := by
      simpa using hvirr.ratCast_mul (q := 2) (by norm_num)
    simpa [hω] using h2.inv
  set a₀ : ℝ := (Complex.arg (d₁ * (starRingEnd ℂ) d₂) / Real.pi) / (2 * v) with ha₀
  have hτM : ∀ M : ℤ, ta1tau v d₁ d₂ M = (M : ℝ) * ω - a₀ := by
    intro M; unfold ta1tau; rw [hω, ha₀]; ring
  obtain ⟨M, m, hψ⟩ := ta1_pair_param S hSm hS1 hSp ω hωirr hω0 a₀
  set τ' : ℝ := (M : ℝ) * ω - a₀ - (m : ℝ) with hτ'
  set A₀ : Set ℝ := S ∩ (fun t => τ' - t) ⁻¹' S with hA₀
  have hA₀m : MeasurableSet A₀ := hSm.inter ((measurable_const.sub measurable_id) hSm)
  have hA₀fin : volume A₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono ((Set.inter_subset_left).trans hS1))
  have hA₀pos : 0 < volume A₀ := hψ
  set ε : ℝ := min (1 / 4) ((volume A₀).toReal / 4) with hεdef
  have hvS : 0 < (volume A₀).toReal := ENNReal.toReal_pos hA₀pos.ne' hA₀fin
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεS : ENNReal.ofReal ε + ENNReal.ofReal ε < volume A₀ := by
    rw [← ENNReal.ofReal_add hε0.le hε0.le]
    calc ENNReal.ofReal (ε + ε) ≤ ENNReal.ofReal ((volume A₀).toReal / 2) :=
          ENNReal.ofReal_le_ofReal (by have := min_le_right (1 / 4 : ℝ) ((volume A₀).toReal / 4); linarith)
      _ < ENNReal.ofReal (volume A₀).toReal := by
          apply (ENNReal.ofReal_lt_ofReal_iff hvS).2; linarith
      _ = volume A₀ := ENNReal.ofReal_toReal hA₀fin
  obtain ⟨I, C₂, hIinf, hC₂, hIk⟩ := ta1_L41 α β hα hirr F c hc ε hε0 hε1
  choose! Pset hPsub hPm hPv hPr using fun k (hk : k ∈ I) => (hIk k hk).2
  set A : ℕ → Set ℝ := fun k =>
    if k ∈ I then (Pset k ∩ (fun t => τ' - t) ⁻¹' Pset k) else ∅ with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k; by_cases hk : k ∈ I
    · simp only [A, hk, if_true]
      exact (hPm k hk).inter ((measurable_const.sub measurable_id) (hPm k hk))
    · simp [A, hk]
  set c₀ : ENNReal := volume A₀ - (ENNReal.ofReal ε + ENNReal.ofReal ε) with hc₀
  have hc₀pos : 0 < c₀ := tsub_pos_of_lt hεS
  have hmeas : ∀ k ∈ I, c₀ ≤ volume (A₀ ∩ A k) := by
    intro k hk
    simp only [A, hk, if_true]
    have := ta1_good_lb S (Pset k) τ' hS1 (hPsub k hk) (hPm k hk) ε (by linarith) (hPv k hk)
    rw [hc₀, ← tsub_tsub]
    exact this
  obtain ⟨t₀, ht₀A, hsel⟩ := w6_reverse_fatou_selection A₀ A I c₀ hA₀m hA₀fin hAm hIinf hc₀pos hmeas
  have ht₀S : t₀ ∈ S := ht₀A.1
  set t₁ : ℝ := τ' - t₀ with ht₁
  have ht₁S : t₁ ∈ S := ht₀A.2
  -- conjugate identity
  have hconj : ∀ j : ℤ, ‖ta1Q v d₁ d₂ (t₁ + (m : ℝ) - (j : ℝ))‖ = ‖ta1Q v d₁ d₂ (t₀ + (j : ℝ))‖ := by
    intro j
    have := ta1_Q_conj v hv d₁ d₂ hd₁ (M : ℤ) (t₀ + (j : ℝ)) (t₁ + (m : ℝ) - (j : ℝ)) (by
      rw [hτM]; push_cast; rw [ht₁, hτ']; ring)
    exact this
  -- real-valued data
  set G : ℝ → ℝ := fun t => ‖g t‖ with hG
  set Pn : ℝ → ℝ := fun t => ‖ta1P α β F c t‖ with hPn
  set Qn : ℝ → ℝ := fun t => ‖ta1Q v d₁ d₂ t‖ with hQn
  have hd0 := hSr t₀ ht₀S
  have hd1 := hSr t₁ ht₁S
  have hrec0 : ∀ n : ℤ, Pn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ)) =
      Qn (t₀ + (n : ℝ)) * G (t₀ + (n : ℝ) - 1) := fun n => (hd0 n).1
  have hrec1 : ∀ n : ℤ, Pn (t₁ + (n : ℝ)) * G (t₁ + (n : ℝ)) =
      Qn (t₁ + (n : ℝ)) * G (t₁ + (n : ℝ) - 1) := fun n => (hd1 n).1
  have hP0 : ∀ n : ℤ, 0 < Pn (t₀ + (n : ℝ)) := fun n => norm_pos_iff.mpr (hd0 n).2.2.1
  have hP1 : ∀ n : ℤ, 0 < Pn (t₁ + (n : ℝ)) := fun n => norm_pos_iff.mpr (hd1 n).2.2.1
  have hQ1 : ∀ n : ℤ, 0 < Qn (t₁ + (n : ℝ)) := fun n => norm_pos_iff.mpr (hd1 n).2.2.2
  have hG0pos : 0 < G (t₀ - 1) := by
    have := (hd0 (-1)).2.1
    simp only [hG]
    apply norm_pos_iff.mpr
    convert this using 2
    push_cast; ring
  have hG1pos : 0 < G (t₁ - 1) := by
    have := (hd1 (-1)).2.1
    simp only [hG]
    apply norm_pos_iff.mpr
    convert this using 2
    push_cast; ring
  set Bd : ℝ := ∑ k ∈ F, ‖c k‖ with hBd
  have hBdpos : 0 < Bd := by
    obtain ⟨k₀, hk₀, hck⟩ := hc
    exact lt_of_lt_of_le (norm_pos_iff.mpr hck)
      (Finset.single_le_sum (f := fun k => ‖c k‖) (fun k _ => norm_nonneg _) hk₀)
  have hbd : ∀ t, Pn t ≤ Bd := fun t => ta1_norm_P_le α β F c t
  have hP0' : 0 < Pn t₀ := by simpa using hP0 0
  set K' : ℝ := ∏ j ∈ Finset.range (m + 1), Qn (t₁ + (m : ℝ) - (j : ℝ)) with hK'
  have hK'pos : 0 < K' := Finset.prod_pos (fun j _ => by
    have := hQ1 ((m : ℤ) - (j : ℤ)); push_cast at this
    simpa [sub_eq_add_neg, add_assoc] using this)
  set cstar : ℝ := G (t₀ - 1) * G (t₁ - 1) * K' * (C₂ / (Bd ^ m * Pn t₀)) with hcstar
  have hcstarpos : 0 < cstar := by positivity
  obtain ⟨M₁, hM₁⟩ := hSd (min 1 (cstar / 2)) (lt_min one_pos (by positivity))
  have hJinf : {k : ℕ | k ∈ I ∧ t₀ ∈ A k}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n, hn, han, hnA⟩ := hsel (a + 1)
    exact ⟨n, ⟨hn, hnA⟩, by omega⟩
  obtain ⟨k, hkJ, hkM⟩ := ta1_exists_large α hirr _ hJinf (M₁ + m)
  obtain ⟨hkI, hkA⟩ := hkJ
  have hkA' : t₀ ∈ Pset k ∩ (fun t => τ' - t) ⁻¹' Pset k := by simpa [A, hkI] using hkA
  have hkP0 : t₀ ∈ Pset k := hkA'.1
  have hkP1 : t₁ ∈ Pset k := hkA'.2
  set Nk := N α k with hNk
  have hmN : m ≤ Nk := by omega
  have hratio := hPr k hkI t₀ hkP0 t₁ hkP1
  have hconj' : ∀ j : ℤ, Qn (t₁ + (m : ℝ) - (j : ℝ)) = Qn (t₀ + (j : ℝ)) := hconj
  have hlow := ta1_coreB G Pn Qn t₀ t₁ m Nk hmN Bd hBdpos (fun t => norm_nonneg _)
    hrec0 hrec1 hP0 hP1 hQ1 hconj' hbd C₂ hC₂.le hratio
  have hd1' := hM₁ (Nk : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega) t₀ ht₀S
  have hd2' := hM₁ (-((Nk - m : ℕ) : ℤ) - 1) (by
    rw [abs_of_nonpos (by omega)]; omega) t₁ ht₁S
  have e1 : g (t₀ + ((Nk : ℤ) : ℝ)) = g (t₀ + (Nk : ℝ)) := by simp
  have e2 : g (t₁ + ((-((Nk - m : ℕ) : ℤ) - 1 : ℤ) : ℝ)) = g (t₁ - ((Nk - m : ℕ) : ℝ) - 1) := by
    congr 1; push_cast; ring
  rw [e1] at hd1'
  rw [e2] at hd2'
  have hg1 : G (t₀ + (Nk : ℝ)) < min 1 (cstar / 2) := hd1'
  have hg2 : G (t₁ - ((Nk - m : ℕ) : ℝ) - 1) < min 1 (cstar / 2) := hd2'
  have hG0a : 0 ≤ G (t₀ + (Nk : ℝ)) := norm_nonneg _
  have hG0b : 0 ≤ G (t₁ - ((Nk - m : ℕ) : ℝ) - 1) := norm_nonneg _
  have hprod : G (t₀ + (Nk : ℝ)) * G (t₁ - ((Nk - m : ℕ) : ℝ) - 1) < cstar / 2 := by
    have hm2 := min_le_right 1 (cstar / 2)
    have hm1 := min_le_left 1 (cstar / 2)
    calc G (t₀ + (Nk : ℝ)) * G (t₁ - ((Nk - m : ℕ) : ℝ) - 1)
        ≤ G (t₀ + (Nk : ℝ)) * 1 := by gcongr; linarith
      _ < min 1 (cstar / 2) := by rw [mul_one]; exact hg1
      _ ≤ cstar / 2 := hm2
  have : cstar ≤ G (t₀ + (Nk : ℝ)) * G (t₁ - ((Nk - m : ℕ) : ℝ) - 1) := hlow
  linarith

/-- Theorem A, the relation has no nonzero solution when `α` is irrational and the
coefficients `d₁, d₂` are nonzero. -/
theorem relNoSol_irrational (α v : ℝ) (hα : 0 < α) (hv : 0 < v) (hirr : Irrational α)
    (F : Finset ℤ) (c : ℤ → ℂ) (d₁ d₂ : ℂ) (β : ℝ) (g : ℝ → ℂ) (hg : MemLp g 2 volume)
    (hg0 : ¬ (g =ᵐ[volume] 0)) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hc : ∃ k ∈ F, c k ≠ 0) :
    ¬ (∀ᵐ t ∂volume, g t * (e (-(β * α * t)) *
          ∑ k ∈ F, c k * e ((k : ℝ) * α * t)) =
        g (t - 1) * (d₁ * e (v * t) + d₂ * e (-(v * t)))) := by
  intro hrel
  by_cases hvirr : Irrational v
  · exact ta1_caseB α v β hα hv hirr hvirr F c d₁ d₂ g hg hg0 hd₁ hc hrel
  · exact ta1_caseA_rat α v β hα hv hirr hvirr F c d₁ d₂ g hg hg0 hd₁ hc hrel

end HRTSym

end

end
