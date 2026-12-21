module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt
public import HRTSym.Infra.EBasic
public import HRTSym.Infra.DZAll
public import HRTSym.Infra.ContFrac
public import HRTSym.Infra.RiemannSum
public import HRTSym.Infra.BadSet
import all HRTSym.Infra.BadSet
import all HRTSym.Infra.ContFrac

/-!
# Lemma 4.1 from DZ Proposition 2.1 (packet L41)

Per-root estimates (circle roots via DZ, off-circle roots via the Riemann-sum ratio),
combination over a multiset of roots, and the factorisation of the Laurent polynomial.
-/

public section

noncomputable section

open MeasureTheory Set

namespace HRTSym

lemma l41_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma l41_fwd (a s t x : ℝ) :
    ‖e (a * (t + x)) - e s‖ = ‖e (Int.fract (s - a * t)) - e (a * x)‖ := by
  have h1 : e (a * (t + x)) - e s = e (a * t) * (e (a * x) - e (s - a * t)) := by
    rw [mul_sub, ← l41_e_add, ← l41_e_add]; congr 2 <;> ring
  rw [h1, norm_mul, norm_e, one_mul, norm_sub_rev, par_e_fract]

lemma l41_bwd (a s t x : ℝ) :
    ‖e (a * (t + -x)) - e s‖ = ‖e (Int.fract (a * t - s)) - e (a * x)‖ := by
  have h1 : e (a * (t + -x)) - e s = e (s - a * x) * (e (a * t - s) - e (a * x)) := by
    rw [mul_sub, ← l41_e_add, ← l41_e_add]; congr 2 <;> ring
  rw [h1, norm_mul, norm_e, one_mul, par_e_fract]


lemma l41_prod_fwd (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (1 : ℤ) N, f m = ∏ n ∈ Finset.Icc 1 N, f (n : ℤ) := by
  refine Finset.prod_nbij' (fun m => m.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp; omega
  · intro n hn; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

lemma l41_prod_bwd (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), f m = ∏ n ∈ Finset.Icc 1 N, f (-(n : ℤ)) := by
  refine Finset.prod_nbij' (fun m => (-m).toNat) (fun n => -(n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp; omega
  · intro n hn; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

/-- forward product over a multiset of roots -/
def l41Fw (a : ℝ) (R : Multiset ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∏ m ∈ Finset.Icc (1 : ℤ) N, (R.map fun ρ => ‖e (a * (t + (m : ℝ))) - ρ‖).prod

/-- backward product over a multiset of roots -/
def l41Bw (a : ℝ) (R : Multiset ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), (R.map fun ρ => ‖e (a * (t + (m : ℝ))) - ρ‖).prod

lemma l41_sep {a δ u : ℝ} {N : ℕ} (hu : u ∈ Icc (0 : ℝ) 1) (hnot : u ∉ w5BadSet δ N a) :
    δ / N ≤ distInt u / N ∧ ∀ n ∈ Finset.Icc 1 N,
      δ / N ≤ distInt (u - (n : ℝ) * a) ∧ δ / N ≤ distInt (u - (n : ℝ) / (N : ℝ)) := by
  simp only [w5BadSet, mem_ofPred_eq, not_and, not_or, not_exists] at hnot
  obtain ⟨h0, h1⟩ := hnot hu
  refine ⟨not_lt.mp h0, fun n hn => ?_⟩
  have := h1 n hn
  exact ⟨not_lt.mp this.1, not_lt.mp this.2⟩


/-- the bad set of times for a circle root `e s` -/
def l41Bad (a s δ : ℝ) (N : ℕ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract (1 * (s - a * t)) ∈ w5BadSet δ N a} ∪
  {t | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract ((-1) * (s - a * t)) ∈ w5BadSet δ N a}

lemma l41_badSet_sub (δ a : ℝ) (N : ℕ) : w5BadSet δ N a ⊆ Icc 0 1 := fun _ h => h.1

lemma l41_bad_props {a : ℝ} (ha : 0 < a) (s δ : ℝ) (N : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hN : 1 ≤ N) :
    l41Bad a s δ N ⊆ Icc 0 1 ∧ MeasurableSet (l41Bad a s δ N) ∧
      volume (l41Bad a s δ N) ≤ ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t (h | h) <;> exact h.1
  · have hm : ∀ σ : ℝ, MeasurableSet {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        Int.fract (σ * (s - a * t)) ∈ w5BadSet δ N a} := by
      intro σ
      exact measurableSet_Icc.inter
        ((measurable_fract.comp (by fun_prop)) (w5_measurable_badSet δ a N))
    exact (hm 1).union (hm (-1))
  · have hb := w5_measure_badSet δ a N hδ0 hδ1 hN
    have h1 := w5_measure_fract_pullback ha s (σ := 1) (Or.inl rfl)
      (w5_measurable_badSet δ a N) (l41_badSet_sub δ a N)
    have h2 := w5_measure_fract_pullback ha s (σ := -1) (Or.inr rfl)
      (w5_measurable_badSet δ a N) (l41_badSet_sub δ a N)
    calc volume (l41Bad a s δ N)
        ≤ volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract (1 * (s - a * t)) ∈ w5BadSet δ N a} +
          volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract ((-1) * (s - a * t)) ∈ w5BadSet δ N a} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((⌈a⌉ : ℝ) / a) * ENNReal.ofReal (6 * δ) +
          ENNReal.ofReal ((⌈a⌉ : ℝ) / a) * ENNReal.ofReal (6 * δ) :=
          add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ = ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) := by
          have hC : 0 ≤ (⌈a⌉ : ℝ) / a := div_nonneg (by exact_mod_cast Int.ceil_nonneg ha.le) ha.le
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring


lemma l41_exists_e {ρ : ℂ} (hρ : ‖ρ‖ = 1) : ∃ s : ℝ, e s = ρ := by
  refine ⟨Complex.arg ρ / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I ρ
  rw [hρ, Complex.ofReal_one, one_mul] at h
  unfold e
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg ρ / (2 * Real.pi) : ℝ) : ℂ) =
    (Complex.arg ρ : ℝ) * Complex.I by push_cast; field_simp]
  exact h

/-- DZ data (output of `dzAll_of_dz`). -/
lemma l41_circle {a : ℝ} (ha0 : 0 < a) (E : Set ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100)
    (hZ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, 100 < (a.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (a.convergent k).den ≤ distInt x / (a.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (a.convergent k).den,
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) * a) ∧
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) / ((a.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ≤ c₁)
    {ρ : ℂ} (hρ : ‖ρ‖ = 1) :
    ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ ∀ k ∈ E, 100 < (a.convergent k).den →
      ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ MeasurableSet B ∧
        volume B ≤ ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 1 \ B, ∀ t₁ ∈ Icc (0 : ℝ) 1 \ B,
          q₂ ≤ l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ∧
          l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ≤ q₁ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hZ
  obtain ⟨s, hs⟩ := l41_exists_e hρ
  refine ⟨c₁ / c₂, c₂ / c₁, div_pos hc₁ hc₂, div_pos hc₂ hc₁, fun k hk hN => ?_⟩
  set N := (a.convergent k).den with hNdef
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hB1, hB2, hB3⟩ := l41_bad_props ha0 s δ N hδ0 (by linarith) hN1
  refine ⟨l41Bad a s δ N, hB1, hB2, hB3, ?_⟩
  intro t₀ ht₀ t₁ ht₁
  -- forward bound at t₀
  have key : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ t ∈ (Icc (0 : ℝ) 1 \ l41Bad a s δ N),
      c₂ ≤ ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract (σ * (s - a * t))) - e (a * (n : ℝ))‖ ∧
      ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract (σ * (s - a * t))) - e (a * (n : ℝ))‖ ≤ c₁ := by
    intro σ hσ t ht
    have hnot : Int.fract (σ * (s - a * t)) ∉ w5BadSet δ N a := by
      intro hm
      apply ht.2
      rcases hσ with rfl | rfl
      · exact Or.inl ⟨ht.1, hm⟩
      · exact Or.inr ⟨ht.1, hm⟩
    have hmem : Int.fract (σ * (s - a * t)) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    exact hc k hk hN _ hmem (l41_sep hmem hnot)
  have hF := key 1 (Or.inl rfl) t₀ ht₀
  have hB := key (-1) (Or.inr rfl) t₁ ht₁
  have eF : l41Fw a {ρ} t₀ N =
      ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract (1 * (s - a * t₀))) - e (a * (n : ℝ))‖ := by
    unfold l41Fw
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [l41_prod_fwd (fun m => ‖e (a * (t₀ + (m : ℝ))) - ρ‖)]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [Int.cast_natCast, ← hs, one_mul]
    exact l41_fwd a s t₀ n
  have eB : l41Bw a {ρ} t₁ N =
      ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract ((-1) * (s - a * t₁))) - e (a * (n : ℝ))‖ := by
    unfold l41Bw
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [l41_prod_bwd (fun m => ‖e (a * (t₁ + (m : ℝ))) - ρ‖)]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [Int.cast_neg, Int.cast_natCast, ← hs]
    rw [l41_bwd a s t₁ n, show (-1 : ℝ) * (s - a * t₁) = a * t₁ - s by ring]
  rw [eF, eB]
  have hFpos : 0 < ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract (1 * (s - a * t₀))) - e (a * (n : ℝ))‖ :=
    lt_of_lt_of_le hc₂ hF.1
  have hBnn : 0 ≤ ∏ n ∈ Finset.Icc 1 N, ‖e (Int.fract ((-1) * (s - a * t₁))) - e (a * (n : ℝ))‖ :=
    le_trans hc₂.le hB.1
  exact ⟨div_le_div₀ hBnn hB.1 hFpos hF.2, div_le_div₀ hc₁.le hB.2 hc₂ hF.1⟩

lemma l41_off {a : ℝ} (hirr : Irrational a) (ha0 : 0 < a) (E : Set ℕ) (δ : ℝ)
    {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) :
    ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ ∀ k ∈ E, 100 < (a.convergent k).den →
      ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ MeasurableSet B ∧
        volume B ≤ ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 1 \ B, ∀ t₁ ∈ Icc (0 : ℝ) 1 \ B,
          q₂ ≤ l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ∧
          l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ≤ q₁ := by
  set L := 2 * Real.pi / |1 - ‖ρ‖| with hL
  refine ⟨Real.exp (4 * L), Real.exp (-(4 * L)), Real.exp_pos _, Real.exp_pos _, fun k hk hN => ?_⟩
  refine ⟨∅, empty_subset _, MeasurableSet.empty, by simp, ?_⟩
  intro t₀ _ t₁ _
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [Real.convergent_zero] at hN
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hNN : N a k = (a.convergent k).den := rfl
  have hN1 : 1 ≤ N a k := by rw [hNN]; omega
  have hNpos : (0 : ℝ) < (N a k : ℝ) := by exact_mod_cast hN1
  have hap : |a - (p a k : ℝ) / (N a k : ℝ)| ≤ 1 / (N a k : ℝ) ^ 2 := by
    refine (w3_abs_sub_p_div_N_le hirr k).trans ?_
    have hm : (N a k : ℝ) ≤ (N a (k + 1) : ℝ) := by exact_mod_cast w3_N_mono hirr k
    rw [sq]
    exact one_div_le_one_div_of_le (mul_pos hNpos hNpos) (by gcongr)
  have hcop : IsCoprime (p a k) (N a k : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact w3_coprime_p_N hirr hk1
  have h := w5_offcircle_ratio hρ hN1 hap hcop t₀ t₁
  have eF : l41Fw a {ρ} t₀ (a.convergent k).den =
      ∏ n ∈ Finset.Icc 1 (N a k), ‖e (a * (t₀ + (n : ℝ))) - ρ‖ := by
    unfold l41Fw
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [l41_prod_fwd (fun m => ‖e (a * (t₀ + (m : ℝ))) - ρ‖)]
    simp only [Int.cast_natCast]
    rfl
  have eB : l41Bw a {ρ} t₁ (a.convergent k).den =
      ∏ n ∈ Finset.Icc (-(N a k : ℤ)) (-1), ‖e (a * (t₁ + n)) - ρ‖ := by
    unfold l41Bw
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rfl
  rw [eF, eB]
  exact ⟨h.1, h.2⟩


lemma l41Fw_cons (a : ℝ) (ρ : ℂ) (R : Multiset ℂ) (t : ℝ) (N : ℕ) :
    l41Fw a (ρ ::ₘ R) t N = l41Fw a {ρ} t N * l41Fw a R t N := by
  unfold l41Fw
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [Multiset.map_cons]

lemma l41Bw_cons (a : ℝ) (ρ : ℂ) (R : Multiset ℂ) (t : ℝ) (N : ℕ) :
    l41Bw a (ρ ::ₘ R) t N = l41Bw a {ρ} t N * l41Bw a R t N := by
  unfold l41Bw
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [Multiset.map_cons]

lemma l41Fw_zero (a : ℝ) (t : ℝ) (N : ℕ) : l41Fw a 0 t N = 1 := by
  simp [l41Fw]

lemma l41Bw_zero (a : ℝ) (t : ℝ) (N : ℕ) : l41Bw a 0 t N = 1 := by
  simp [l41Bw]

lemma l41_multiset {a : ℝ} (hirr : Irrational a) (ha0 : 0 < a) (E : Set ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100)
    (hZ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, 100 < (a.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (a.convergent k).den ≤ distInt x / (a.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (a.convergent k).den,
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) * a) ∧
              δ / (a.convergent k).den ≤ distInt (x - (n : ℝ) / ((a.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (a.convergent k).den, ‖e x - e (a * (n : ℝ))‖ ≤ c₁)
    (R : Multiset ℂ) :
    ∃ Q₁ Q₂ : ℝ, 0 < Q₁ ∧ 0 < Q₂ ∧ ∀ k ∈ E, 100 < (a.convergent k).den →
      ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ MeasurableSet B ∧
        volume B ≤ (Multiset.card R : ENNReal) * ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 1 \ B, ∀ t₁ ∈ Icc (0 : ℝ) 1 \ B,
          Q₂ ≤ l41Bw a R t₁ (a.convergent k).den / l41Fw a R t₀ (a.convergent k).den ∧
          l41Bw a R t₁ (a.convergent k).den / l41Fw a R t₀ (a.convergent k).den ≤ Q₁ := by
  induction R using Multiset.induction_on with
  | empty =>
    refine ⟨1, 1, one_pos, one_pos, fun k hk hN => ⟨∅, empty_subset _, MeasurableSet.empty, by simp,
      fun t₀ _ t₁ _ => ?_⟩⟩
    simp [l41Fw_zero, l41Bw_zero]
  | cons ρ R ih =>
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := ih
    obtain ⟨q₁, q₂, hq₁, hq₂, hq⟩ : ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ ∀ k ∈ E,
        100 < (a.convergent k).den →
        ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ MeasurableSet B ∧
          volume B ≤ ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) ∧
          ∀ t₀ ∈ Icc (0 : ℝ) 1 \ B, ∀ t₁ ∈ Icc (0 : ℝ) 1 \ B,
            q₂ ≤ l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ∧
            l41Bw a {ρ} t₁ (a.convergent k).den / l41Fw a {ρ} t₀ (a.convergent k).den ≤ q₁ := by
      by_cases hρ : ‖ρ‖ = 1
      · exact l41_circle ha0 E δ hδ0 hδ1 hZ hρ
      · exact l41_off hirr ha0 E δ hρ
    refine ⟨q₁ * Q₁, q₂ * Q₂, mul_pos hq₁ hQ₁, mul_pos hq₂ hQ₂, fun k hk hN => ?_⟩
    obtain ⟨B₁, hB₁s, hB₁m, hB₁v, hB₁⟩ := hq k hk hN
    obtain ⟨B₂, hB₂s, hB₂m, hB₂v, hB₂⟩ := hQ k hk hN
    refine ⟨B₁ ∪ B₂, union_subset hB₁s hB₂s, hB₁m.union hB₂m, ?_, ?_⟩
    · calc volume (B₁ ∪ B₂) ≤ volume B₁ + volume B₂ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) +
            (Multiset.card R : ENNReal) * ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) :=
            add_le_add hB₁v hB₂v
        _ = (Multiset.card (ρ ::ₘ R) : ENNReal) * ENNReal.ofReal (12 * ((⌈a⌉ : ℝ) / a) * δ) := by
            rw [Multiset.card_cons]; push_cast; ring
    · intro t₀ ht₀ t₁ ht₁
      have h0₁ : t₀ ∈ Icc (0 : ℝ) 1 \ B₁ := ⟨ht₀.1, fun h => ht₀.2 (Or.inl h)⟩
      have h0₂ : t₀ ∈ Icc (0 : ℝ) 1 \ B₂ := ⟨ht₀.1, fun h => ht₀.2 (Or.inr h)⟩
      have h1₁ : t₁ ∈ Icc (0 : ℝ) 1 \ B₁ := ⟨ht₁.1, fun h => ht₁.2 (Or.inl h)⟩
      have h1₂ : t₁ ∈ Icc (0 : ℝ) 1 \ B₂ := ⟨ht₁.2 |> fun _ => ht₁.1, fun h => ht₁.2 (Or.inr h)⟩
      obtain ⟨a1, a2⟩ := hB₁ t₀ h0₁ t₁ h1₁
      obtain ⟨b1, b2⟩ := hB₂ t₀ h0₂ t₁ h1₂
      rw [l41Fw_cons, l41Bw_cons, mul_div_mul_comm]
      exact ⟨mul_le_mul a1 b1 hQ₂.le (hq₂.le.trans a1),
        mul_le_mul a2 b2 (hQ₂.le.trans b1) hq₁.le⟩


lemma l41_norm_multiset_prod (R : Multiset ℂ) (z : ℂ) :
    ‖(R.map fun ρ => z - ρ).prod‖ = (R.map fun ρ => ‖z - ρ‖).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons ρ R ih => simp [Multiset.map_cons, ih]

lemma l41_e_zpow (x : ℝ) (j : ℤ) : e (j * x) = (e x) ^ j := by
  unfold e
  rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring

lemma l41_factor (a : ℝ) (n : ℕ) (c : ℤ → ℂ)
    (hP : ∃ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t) ≠ 0) :
    ∃ (lead : ℂ) (R : Multiset ℂ), lead ≠ 0 ∧ ∀ t : ℝ,
      ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t)‖ =
        ‖lead‖ * (R.map fun ρ => ‖e (a * t) - ρ‖).prod := by
  classical
  set Q : Polynomial ℂ := ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
    Polynomial.C (c j) * Polynomial.X ^ (j + n).toNat with hQ
  have hz : ∀ t : ℝ, e (a * t) ≠ 0 := fun t h => by
    have := norm_e (a * t); rw [h] at this; simp at this
  have hP' : ∀ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t) =
      (e (a * t)) ^ (-(n : ℤ)) * Q.eval (e (a * t)) := by
    intro t
    rw [hQ, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have h1 : e (j * a * t) = (e (a * t)) ^ j := by
      rw [← l41_e_zpow]; congr 1; ring
    have h2 : (e (a * t)) ^ (-(n : ℤ)) * (e (a * t)) ^ ((j + n).toNat) = (e (a * t)) ^ j := by
      rw [← zpow_natCast, ← zpow_add₀ (hz t)]
      congr 1; omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h1, ← h2]; ring
  have hQ0 : Q ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := hP
    apply ht
    rw [hP', h]; simp
  refine ⟨Q.leadingCoeff, Q.roots, Polynomial.leadingCoeff_ne_zero.mpr hQ0, fun t => ?_⟩
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have hev : Q.eval (e (a * t)) =
      Q.leadingCoeff * (Q.roots.map fun ρ => e (a * t) - ρ).prod := by
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 2
    simp
  rw [hP', hev, norm_mul, norm_zpow, norm_e, one_zpow, one_mul, norm_mul,
    l41_norm_multiset_prod]


lemma l41_ratio_eq (a : ℝ) (n : ℕ) (c : ℤ → ℂ) (lead : ℂ) (R : Multiset ℂ) (hl : lead ≠ 0)
    (hf : ∀ t : ℝ, ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t)‖ =
        ‖lead‖ * (R.map fun ρ => ‖e (a * t) - ρ‖).prod)
    (N : ℕ) (t₀ t₁ : ℝ) :
    (∏ m ∈ Finset.Icc (-(N : ℤ)) (-1),
        ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) /
      (∏ m ∈ Finset.Icc (1 : ℤ) N,
        ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) =
    l41Bw a R t₁ N / l41Fw a R t₀ N := by
  have hne : ‖lead‖ ^ N ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hl)
  have hB : (∏ m ∈ Finset.Icc (-(N : ℤ)) (-1),
        ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) =
      ‖lead‖ ^ N * l41Bw a R t₁ N := by
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, l41Bw]
    congr 2
    simp
  have hF : (∏ m ∈ Finset.Icc (1 : ℤ) N,
        ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) =
      ‖lead‖ ^ N * l41Fw a R t₀ N := by
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, l41Fw]
    congr 2
    simp
  rw [hB, hF, mul_div_mul_left _ _ hne]

theorem lemma41_of_dz
    (hDZ : ∀ (α : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1) (E : Set ℕ)
    (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100),
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, Odd k → 100 < (α.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (α.convergent k).den ≤ distInt x / (α.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (α.convergent k).den,
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) * α) ∧
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) / ((α.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ≤ c₁) :
    ∀ (a : ℝ) (ha : 0 < a) (hirr : Irrational a) (n : ℕ) (hn : 1 ≤ n)
    (c : ℤ → ℂ)
    (hP : ∃ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t) ≠ 0)
    (E : Set ℕ) (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((a.convergent k).den : ℝ) / (a.convergent (k + 1)).den ≤
        D * (((a.convergent j).den : ℝ) / (a.convergent (j + 1)).den))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ k ∈ E, 100 < (a.convergent k).den →
        ∃ Pset ⊆ Set.Icc (0 : ℝ) 1, MeasurableSet Pset ∧ ENNReal.ofReal (1 - ε) ≤ volume Pset ∧
          ∀ t₀ ∈ Pset, ∀ t₁ ∈ Pset,
            C₂ ≤ (∏ m ∈ Finset.Icc (-((a.convergent k).den : ℤ)) (-1),
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) /
                  (∏ m ∈ Finset.Icc (1 : ℤ) (a.convergent k).den,
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) ∧
            (∏ m ∈ Finset.Icc (-((a.convergent k).den : ℤ)) (-1),
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) /
                  (∏ m ∈ Finset.Icc (1 : ℤ) (a.convergent k).den,
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) ≤ C₁ := by
  intro a ha hirr n hn c hP E D hE ε hε0 hε1
  obtain ⟨lead, R, hl, hf⟩ := l41_factor a n c hP
  set Ca : ℝ := (⌈a⌉ : ℝ) / a with hCa
  have hceil : (1 : ℝ) ≤ ⌈a⌉ := by exact_mod_cast Int.one_le_ceil_iff.mpr ha
  have hCa0 : 0 < Ca := div_pos (by linarith) ha
  set r : ℝ := (Multiset.card R : ℝ) + 1 with hr
  have hr0 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg (Multiset.card R) : (0 : ℝ) ≤ _)]
  set δ : ℝ := min (1 / 200) (ε / (12 * Ca * r)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : (Multiset.card R : ℝ) * (12 * Ca * δ) ≤ ε := by
    have h1 : δ ≤ ε / (12 * Ca * r) := min_le_right _ _
    have h2 : 12 * Ca * δ ≤ ε / r := by
      calc 12 * Ca * δ ≤ 12 * Ca * (ε / (12 * Ca * r)) := by gcongr
        _ = ε / r := by field_simp
    have h3 : (Multiset.card R : ℝ) * (12 * Ca * δ) ≤ (Multiset.card R : ℝ) * (ε / r) := by
      gcongr
    refine h3.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ (Multiset.card R : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hZ := dzAll_of_dz hDZ a hirr ha E D hE δ hδ0 hδ1
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := l41_multiset hirr ha E δ hδ0 hδ1 hZ R
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun k hk hN => ?_⟩
  obtain ⟨B, hBs, hBm, hBv, hB⟩ := hQ k hk hN
  refine ⟨Icc 0 1 \ B, sdiff_subset, measurableSet_Icc.diff hBm, ?_, ?_⟩
  · have hBε : volume B ≤ ENNReal.ofReal ε := by
      refine hBv.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hδε
    calc ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_sub _ hε0.le]; simp
      _ ≤ volume (Icc (0 : ℝ) 1) - volume B := by
          simpa using tsub_le_tsub_left hBε 1
      _ ≤ volume (Icc 0 1 \ B) := le_measure_sdiff
  · intro t₀ ht₀ t₁ ht₁
    rw [l41_ratio_eq a n c lead R hl hf]
    exact hB t₀ ht₀ t₁ ht₁

end HRTSym
end
end
