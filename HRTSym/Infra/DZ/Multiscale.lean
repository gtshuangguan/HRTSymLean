module

public import Mathlib
public import HRTSym.Infra.DZ.ScaledError
public import HRTSym.Infra.DZ.WeightedAnnulus
public import HRTSym.Infra.DZ.Geometric

public section
noncomputable section
namespace HRTSym

/-- Integer cutoff at scale `x^(3/2)`. -/
def dzL (x : ℝ) : ℤ := ⌈x * Real.sqrt x⌉

lemma dzL_ge (x : ℝ) : x * Real.sqrt x ≤ (dzL x : ℝ) := Int.le_ceil _

lemma dzL_le (x : ℝ) (hx : 1 ≤ x) : (dzL x : ℝ) ≤ 2 * (x * Real.sqrt x) := by
  have h := Int.ceil_lt_add_one (x * Real.sqrt x)
  have : 1 ≤ x * Real.sqrt x := by
    have : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    nlinarith
  unfold dzL; linarith

lemma dzL_mono {x y : ℝ} (h : x ≤ y) (hx : 0 ≤ x) : dzL x ≤ dzL y := by
  unfold dzL
  apply Int.ceil_mono
  have := Real.sqrt_le_sqrt h
  have h0 := Real.sqrt_nonneg x
  nlinarith [Real.sqrt_nonneg y]

lemma dzL_pos (x : ℝ) (hx : 1 ≤ x) : 0 < dzL x := by
  have : (0 : ℝ) < dzL x := by
    have := dzL_ge x
    have : 1 ≤ x * Real.sqrt x := by
      have : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      nlinarith
    linarith
  exact_mod_cast this

/-- Splitting an annulus sum at a second cutoff. -/
lemma dz_annulus_split (s : Finset ℤ) (a b : ℤ) (hab : a ≤ b) (g : ℤ → ℝ) :
    ∑ j ∈ s.filter (fun j => a ≤ |j|), g j =
      ∑ j ∈ s.filter (fun j => a ≤ |j| ∧ |j| < b), g j +
        ∑ j ∈ s.filter (fun j => b ≤ |j|), g j := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not (s.filter (fun j => a ≤ |j|))
    (fun j => |j| < b) g
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : s.filter (fun j => a ≤ |j| ∧ ¬ |j| < b) = s.filter (fun j => b ≤ |j|) := by
    ext j; simp only [Finset.mem_filter, not_lt]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, le_trans hab h3, h3⟩
  rw [e1] at h
  exact h.symm

lemma dz_xsqrt_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x * Real.sqrt x ≤ y * Real.sqrt y := by
  have := Real.sqrt_le_sqrt h
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- One block of the multiscale argument. -/
theorem dz_block_bound (q c : ℕ → ℤ) (l : ℕ) (G β u : ℝ) (P : ℤ)
    (hq : 1 ≤ q l) (hmono : q l ≤ q (l + 1)) (hG : 1 ≤ G)
    (hgrow : (q (l + 1) : ℝ) ≤ G * q l) (hcop : IsCoprime (c l) (q l))
    (happ : |β - (c l : ℝ) / q l| ≤ 1 / ((q l : ℝ) * q (l + 1)))
    (hP : 0 ≤ P) :
    |∑ j ∈ (Finset.Icc (-P) P).filter
        (fun j => dzL (q l) ≤ |j| ∧ |j| < dzL (q (l + 1))),
      Int.fract (u + β * j) / j| ≤ 1604 * G ^ 2 / Real.sqrt (q l) := by
  classical
  set s := (Finset.Icc (-P) P).filter
        (fun j => dzL (q l) ≤ |j| ∧ |j| < dzL (q (l + 1))) with hsdef
  have hql : (1 : ℝ) ≤ q l := by exact_mod_cast hq
  have hql1 : (1 : ℝ) ≤ q (l + 1) := by exact_mod_cast hq.trans hmono
  have hsq : 1 ≤ Real.sqrt (q l) := by simpa using Real.sqrt_le_sqrt hql
  have hsqpos : 0 < Real.sqrt (q l) := by linarith
  have hrhs : 0 ≤ 1604 * G ^ 2 / Real.sqrt (q l) := by positivity
  by_cases hs : s = ∅
  · rw [hs]; simpa using hrhs
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  obtain ⟨hj0a, hj0b⟩ := Finset.mem_filter.mp hj0
  have hj0a' := Finset.mem_Icc.mp hj0a
  have hj0P : |j0| ≤ P := abs_le.mpr ⟨by linarith [hj0a'.1], hj0a'.2⟩
  have hLl : (q l : ℝ) * Real.sqrt (q l) ≤ (dzL (q l) : ℝ) := dzL_ge _
  have hqL : q l ≤ dzL (q l) := by
    have : (q l : ℝ) ≤ dzL (q l) := by nlinarith
    exact_mod_cast this
  have hLpos : (0 : ℤ) < dzL (q l) := by
    omega
  set P' := min P (dzL (q (l + 1)) - 1) with hP'
  have hP'0 : q l ≤ P' := by
    apply le_min
    · omega
    · omega
  have hsub : s ⊆ Finset.Icc (-P') P' := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have h1 := Finset.mem_Icc.mp hj1
    have h1' : |j| ≤ P := abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
    have h2 : |j| ≤ P' := le_min h1' (by omega)
    exact Finset.mem_Icc.mpr (abs_le.mp h2)
  have hMr : (0 : ℤ) < q l := by omega
  have hLr : 0 < (dzL (q l) : ℝ) := by exact_mod_cast hLpos
  have hsep : ∀ j ∈ s, (dzL (q l) : ℝ) ≤ |(j : ℝ)| := by
    intro j hj
    have := (Finset.mem_filter.mp hj).2.1
    have h : (dzL (q l) : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h
  -- the scale of the next cutoff
  have hnext : (dzL (q (l + 1)) : ℝ) ≤ 2 * (G * Real.sqrt G * ((q l : ℝ) * Real.sqrt (q l))) := by
    have h1 := dzL_le (q (l + 1)) hql1
    have h2 := dz_xsqrt_mono (by positivity : (0:ℝ) ≤ q (l + 1)) hgrow
    have h3 : Real.sqrt (G * q l) = Real.sqrt G * Real.sqrt (q l) := Real.sqrt_mul (by linarith) _
    rw [h3] at h2
    nlinarith
  have hP'real : (P' : ℝ) ≤ dzL (q (l + 1)) := by
    have : P' ≤ dzL (q (l + 1)) := by omega
    exact_mod_cast this
  have hsG : 1 ≤ Real.sqrt G := by simpa using Real.sqrt_le_sqrt hG
  have hs4 : Real.sqrt (4 * G) = 2 * Real.sqrt G := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hupper : (P' : ℝ) ≤ (4 * G) * Real.sqrt (4 * G) * (dzL (q l) : ℝ) := by
    rw [hs4]
    have : 2 * (G * Real.sqrt G * ((q l : ℝ) * Real.sqrt (q l))) ≤
        (4 * G) * (2 * Real.sqrt G) * (dzL (q l) : ℝ) := by
      have hGs : 0 ≤ G * Real.sqrt G := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLl hGs]
    linarith
  have happrox : |β - (c l : ℝ) / q l| * P' ≤ Real.sqrt (4 * G) / Real.sqrt (q l) := by
    rw [hs4]
    have hP'nn : (0 : ℝ) ≤ P' := by exact_mod_cast (show 0 ≤ P' by omega)
    -- P' ≤ 2 q_{l+1} sqrt q_{l+1}
    have hP2 : (P' : ℝ) ≤ 2 * ((q (l + 1) : ℝ) * Real.sqrt (q (l + 1))) :=
      hP'real.trans (dzL_le _ hql1)
    have hsg : Real.sqrt (q (l + 1)) ≤ Real.sqrt G * Real.sqrt (q l) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hgrow
    calc |β - (c l : ℝ) / q l| * P' ≤ (1 / ((q l : ℝ) * q (l + 1))) * (2 * ((q (l + 1) : ℝ) * Real.sqrt (q (l + 1)))) :=
          mul_le_mul happ hP2 hP'nn (by positivity)
      _ = 2 * Real.sqrt (q (l + 1)) / q l := by field_simp
      _ ≤ 2 * (Real.sqrt G * Real.sqrt (q l)) / q l := by gcongr
      _ = 2 * Real.sqrt G / Real.sqrt (q l) := by
          have hsqq : Real.sqrt (q l) * Real.sqrt (q l) = (q l : ℝ) :=
            Real.mul_self_sqrt (by linarith)
          rw [div_eq_div_iff (by linarith) (by positivity)]
          linear_combination (2 * Real.sqrt G) * hsqq
  have herr := dz_scaled_block_error s P' (q l) (c l) hMr (by omega) hcop u β (4 * G)
    (dzL (q l) : ℝ) (by linarith) hLr hupper happrox hsub hsep
  -- main part
  set g : ℤ → ℝ := fun j => Int.fract (u + (c l : ℝ) * j / (q l)) / j with hg
  have hmain : |∑ j ∈ s, g j| ≤ 4 / Real.sqrt (q l) := by
    have hle : dzL (q l) ≤ dzL (q (l + 1)) := dzL_mono (by exact_mod_cast hmono) (by linarith)
    have hsp := dz_annulus_split (Finset.Icc (-P) P) (dzL (q l)) (dzL (q (l + 1))) hle g
    have e : ∑ j ∈ s, g j = ∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q l) ≤ |j|), g j -
        ∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q (l + 1)) ≤ |j|), g j := by
      rw [hsp]; ring
    have hLl1 : 0 < dzL (q (l + 1)) := by omega
    have a1 := dz_weighted_annulus (dzL (q l)) P (q l) (c l) u hLpos hP hMr
    have a2 := dz_weighted_annulus (dzL (q (l + 1))) P (q l) (c l) u hLl1 hP hMr
    have hlr : (dzL (q l) : ℝ) ≤ dzL (q (l + 1)) := by exact_mod_cast hle
    have b2 : 2 * (q l : ℝ) / (dzL (q (l + 1)) : ℝ) ≤ 2 * (q l : ℝ) / (dzL (q l) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hLr hlr
    have b3 : 2 * (q l : ℝ) / (dzL (q l) : ℝ) ≤ 2 / Real.sqrt (q l) := by
      rw [div_le_div_iff₀ hLr hsqpos]
      nlinarith
    rw [e]
    have := abs_sub (∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q l) ≤ |j|), g j)
      (∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q (l + 1)) ≤ |j|), g j)
    have hh : (2 : ℝ) / Real.sqrt (q l) + 2 / Real.sqrt (q l) = 4 / Real.sqrt (q l) := by ring
    push_cast at a1 a2 ⊢
    linarith
  have hsplit : ∑ j ∈ s, Int.fract (u + β * j) / j =
      ∑ j ∈ s, (Int.fract (u + β * j) - Int.fract (u + (c l : ℝ) * j / (q l))) / j +
        ∑ j ∈ s, g j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; simp only [hg]; ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 100 * (4 * G) ^ 2 / Real.sqrt (q l) + 4 / Real.sqrt (q l) := add_le_add herr hmain
    _ ≤ 1604 * G ^ 2 / Real.sqrt (q l) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hsqpos.le
      nlinarith

/-- Partition of an annulus into scale blocks. -/
lemma dz_block_partition (L : ℕ → ℤ) (hL : Monotone L) (s : Finset ℤ) (g : ℤ → ℝ)
    (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ s.filter (fun j => L a ≤ |j| ∧ |j| < L b), g j =
      ∑ l ∈ Finset.Ico a b,
        ∑ j ∈ s.filter (fun j => L l ≤ |j| ∧ |j| < L (l + 1)), g j := by
  classical
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_filter.mp hj
    omega
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih]
    have h := Finset.sum_filter_add_sum_filter_not
      (s.filter (fun j => L a ≤ |j| ∧ |j| < L (b + 1))) (fun j => |j| < L b) g
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e1 : s.filter (fun j => (L a ≤ |j| ∧ |j| < L (b + 1)) ∧ |j| < L b) =
        s.filter (fun j => L a ≤ |j| ∧ |j| < L b) := by
      ext j; simp only [Finset.mem_filter]
      have : L b ≤ L (b + 1) := hL (Nat.le_succ b)
      constructor
      · rintro ⟨h1, ⟨h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h4⟩; exact ⟨h1, ⟨h2, by omega⟩, h4⟩
    have e2 : s.filter (fun j => (L a ≤ |j| ∧ |j| < L (b + 1)) ∧ ¬ |j| < L b) =
        s.filter (fun j => L b ≤ |j| ∧ |j| < L (b + 1)) := by
      ext j; simp only [Finset.mem_filter]
      have := hL hab
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨by omega, h3⟩, by omega⟩
    rw [e1, e2] at h
    exact h.symm

/-- Symmetric harmonic sum. -/
lemma dz_sym_harmonic (P : ℤ) (hP : 0 ≤ P) :
    ∑ j ∈ (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j|), (1 : ℝ) / |(j : ℝ)| ≤
      2 * ∑ i ∈ Finset.Icc 1 P.toNat, (i : ℝ)⁻¹ := by
  classical
  set S := (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j|) with hS
  have hmaps : ∀ j ∈ S, j.natAbs ∈ Finset.Icc 1 P.toNat := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
    rw [Int.abs_eq_natAbs] at h2
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  have hrw : ∀ j ∈ S, (1 : ℝ) / |(j : ℝ)| = ((j.natAbs : ℕ) : ℝ)⁻¹ := by
    intro j hj
    rw [one_div, Nat.cast_natAbs, Int.cast_abs]
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hfib : (S.filter (fun j => j.natAbs = i)).card ≤ 2 := by
    have : S.filter (fun j => j.natAbs = i) ⊆ {(i : ℤ), -(i : ℤ)} := by
      intro j hj
      have := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card this).trans (Finset.card_le_two)
  have : ∑ j ∈ S.filter (fun j => j.natAbs = i), ((j.natAbs : ℕ) : ℝ)⁻¹ =
      (S.filter (fun j => j.natAbs = i)).card * (i : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun _ => (i : ℝ)⁻¹)]
    · simp
    · intro j hj; rw [(Finset.mem_filter.mp hj).2]
  rw [this]
  have hi0 : 0 ≤ (i : ℝ)⁻¹ := by positivity
  have : ((S.filter (fun j => j.natAbs = i)).card : ℝ) ≤ 2 := by exact_mod_cast hfib
  nlinarith

lemma dz_harm_log (R : ℕ) (Z : ℝ) (hZ : 1 ≤ Z) (hRZ : (R : ℝ) ≤ Z) :
    ∑ i ∈ Finset.Icc 1 R, (i : ℝ)⁻¹ ≤ 1 + Real.log Z := by
  have hZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ
  by_cases hR : R = 0
  · subst hR; simp; linarith
  have hRp : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hh := harmonic_le_one_add_log R
  have hh' : (∑ j ∈ Finset.Icc 1 R, (j : ℝ)⁻¹) ≤ 1 + Real.log R := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using hh
  have := Real.log_le_log hRp hRZ
  linarith

/-- Sums of fractional parts over a symmetric range are controlled harmonically. -/
lemma dz_fract_sum_harm (P : ℤ) (hP : 0 ≤ P) (T : Finset ℤ)
    (hT : T ⊆ (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j|))
    (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |∑ j ∈ T, f j / j| ≤ 2 * ∑ i ∈ Finset.Icc 1 P.toNat, (i : ℝ)⁻¹ := by
  calc _ ≤ ∑ j ∈ T, |f j / j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ T, (1 : ℝ) / |(j : ℝ)| := by
        apply Finset.sum_le_sum
        intro j hj
        have hj1 := (Finset.mem_filter.mp (hT hj)).2
        have : (1 : ℝ) ≤ |(j : ℝ)| := by
          have : ((1 : ℤ) : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast hj1
          simpa using this
        rw [abs_div, abs_of_nonneg (hf j).1]
        exact div_le_div_of_nonneg_right (hf j).2 (by linarith)
    _ ≤ ∑ j ∈ (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j|), (1 : ℝ) / |(j : ℝ)| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hT
        intro j _ _; positivity
    _ ≤ _ := dz_sym_harmonic P hP

theorem dz_multiscale (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q c : ℕ → ℤ) (k : ℕ) (μ : ℝ), 1 ≤ μ →
      (∀ l, 1 ≤ q l) → q 0 = 1 → (∀ l, q l ≤ q (l + 1)) →
      (∀ l, 2 * q l ≤ q (l + 2)) →
      (∀ l, l < k → (q (l + 1) : ℝ) ≤ C * μ * q l) →
      (∀ l, IsCoprime (c l) (q l)) →
      (∀ l m, l ≤ m → |(c m : ℝ) / q m - (c l : ℝ) / q l| ≤ 1 / ((q l : ℝ) * q (l + 1))) →
      ∀ (P : ℤ), 0 ≤ P → P < q k → ∀ u : ℝ,
        |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j|),
          Int.fract (u + ((c k : ℝ) / q k) * j) / j| ≤ K * μ := by
  refine ⟨24 + 4 * C + 12832 * C ^ 2, by positivity, ?_⟩
  intro q c k μ hμ hq hq0 hmono h2 hgrow hcop happ P hP hPk u
  classical
  set β : ℝ := (c k : ℝ) / q k with hβ
  have hfr : ∀ j : ℤ, 0 ≤ Int.fract (u + β * j) ∧ Int.fract (u + β * j) ≤ 1 :=
    fun j => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hμ4 : (1 : ℝ) ≤ μ ^ 4 := one_le_pow₀ hμ
  have hlogμ : Real.log μ ≤ μ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogC : Real.log C ≤ C := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hK : (0 : ℝ) ≤ 24 + 4 * C + 12832 * C ^ 2 := by positivity
  by_cases hcase : (q k : ℝ) < μ ^ 4
  · -- everything is below the polynomial cutoff
    have h1 := dz_fract_sum_harm P hP _ (Finset.Subset.refl _) (fun j => Int.fract (u + β * j)) hfr
    have hPR : ((P.toNat : ℕ) : ℝ) ≤ μ ^ 4 := by
      have : (P.toNat : ℤ) = P := Int.toNat_of_nonneg hP
      have hPr : (P : ℝ) < q k := by exact_mod_cast hPk
      have : ((P.toNat : ℕ) : ℝ) = P := by exact_mod_cast this
      linarith
    have h2' := dz_harm_log P.toNat (μ ^ 4) hμ4 hPR
    have hl4 : Real.log (μ ^ 4) = 4 * Real.log μ := by simp [Real.log_pow]
    calc _ ≤ _ := h1
      _ ≤ 2 * (1 + 4 * Real.log μ) := by rw [hl4] at h2'; linarith
      _ ≤ (24 + 4 * C + 12832 * C ^ 2) * μ := by nlinarith [mul_le_mul_of_nonneg_left hμ (show (0:ℝ) ≤ 4 * C + 12832 * C ^ 2 by positivity)]
  · replace hcase := not_lt.mp hcase
    have hex : ∃ l, μ ^ 4 ≤ (q l : ℝ) := ⟨k, hcase⟩
    set l1 := Nat.find hex with hl1
    have hl1spec : μ ^ 4 ≤ (q l1 : ℝ) := Nat.find_spec hex
    have hl1k : l1 ≤ k := Nat.find_min' hex hcase
    have hG : 1 ≤ C * μ := by nlinarith
    have hql1 : (q l1 : ℝ) ≤ C * μ ^ 5 := by
      rcases Nat.eq_zero_or_pos l1 with h0 | hpos
      · rw [h0, hq0]; push_cast
        have : (1 : ℝ) ≤ μ ^ 5 := one_le_pow₀ hμ
        nlinarith
      · obtain ⟨m, hm⟩ : ∃ m, l1 = m + 1 := ⟨l1 - 1, by omega⟩
        have hlt : (q m : ℝ) < μ ^ 4 := by
          have := Nat.find_min hex (show m < l1 by omega)
          exact not_le.mp (by simpa using this)
        have := hgrow m (by omega)
        rw [hm]
        have hqm : (0 : ℝ) ≤ q m := by have := hq m; positivity
        calc (q (m + 1) : ℝ) ≤ C * μ * q m := this
          _ ≤ C * μ * μ ^ 4 := by gcongr
          _ = C * μ ^ 5 := by ring
    have hL1pos : 0 < dzL (q l1) := dzL_pos _ (by exact_mod_cast hq l1)
    have hq1r : (1 : ℝ) ≤ q l1 := by exact_mod_cast hq l1
    -- the small part
    have hLZ : (dzL (q l1) : ℝ) ≤ 2 * (C * μ ^ 5) ^ 2 := by
      have h := dzL_le (q l1) hq1r
      have hs : Real.sqrt (q l1) ≤ q l1 := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q l1 by linarith)
        nlinarith [Real.sqrt_nonneg (q l1 : ℝ), Real.sq_sqrt (show (0:ℝ) ≤ q l1 by linarith)]
      have h0 : 0 ≤ (q l1 : ℝ) := by linarith
      have : (q l1 : ℝ) * (q l1) ≤ (C * μ ^ 5) ^ 2 := by
        rw [sq]; exact mul_le_mul hql1 hql1 h0 (by positivity)
      nlinarith
    have hZ1 : (1 : ℝ) ≤ 2 * (C * μ ^ 5) ^ 2 := by
      have : (1 : ℝ) ≤ C * μ ^ 5 := by
        have : (1 : ℝ) ≤ μ ^ 5 := one_le_pow₀ hμ
        nlinarith
      nlinarith
    have hsmall : |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j| ∧ |j| < dzL (q l1)),
        Int.fract (u + β * j) / j| ≤ 4 + 4 * C + 20 * μ := by
      set Lc := dzL (q l1) with hLc
      have hsub : (Finset.Icc (-P) P).filter (fun j => 1 ≤ |j| ∧ |j| < Lc) ⊆
          (Finset.Icc (-(Lc - 1)) (Lc - 1)).filter (fun j => 1 ≤ |j|) := by
        intro j hj
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_filter.mpr
        refine ⟨?_, h2⟩
        have := abs_le.mp (show |j| ≤ Lc - 1 by omega)
        exact Finset.mem_Icc.mpr this
      have h1 := dz_fract_sum_harm (Lc - 1) (by omega) _ hsub
        (fun j => Int.fract (u + β * j)) hfr
      have hR : (((Lc - 1).toNat : ℕ) : ℝ) ≤ 2 * (C * μ ^ 5) ^ 2 := by
        have : (((Lc - 1).toNat : ℕ) : ℤ) = Lc - 1 := Int.toNat_of_nonneg (by omega)
        have h' : (((Lc - 1).toNat : ℕ) : ℝ) = (Lc : ℝ) - 1 := by exact_mod_cast (by omega : (((Lc - 1).toNat : ℕ) : ℤ) = Lc - 1)
        rw [h']; linarith
      have h2' := dz_harm_log _ _ hZ1 hR
      have hlog : Real.log (2 * (C * μ ^ 5) ^ 2) ≤ 1 + 2 * C + 10 * μ := by
        have e : Real.log (2 * (C * μ ^ 5) ^ 2) = Real.log 2 + 2 * (Real.log C + 5 * Real.log μ) := by
          have hC0 : (0 : ℝ) < C := by linarith
          have hμ0 : (0 : ℝ) < μ := by linarith
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul hC0.ne' (by positivity),
            Real.log_pow]
          push_cast; ring
        have h2l : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        rw [e]; nlinarith
      calc _ ≤ _ := h1
        _ ≤ 4 + 4 * C + 20 * μ := by nlinarith
    -- the big part
    have hbig : |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q l1) ≤ |j|),
        Int.fract (u + β * j) / j| ≤ 12832 * C ^ 2 := by
      have hLk : P < dzL (q k) := by
        have h := dzL_ge (q k : ℝ)
        have hqk : (1 : ℝ) ≤ q k := by exact_mod_cast hq k
        have hs1 : 1 ≤ Real.sqrt (q k : ℝ) := by simpa using Real.sqrt_le_sqrt hqk
        have : (q k : ℝ) ≤ dzL (q k) := by nlinarith
        have : q k ≤ dzL (q k) := by exact_mod_cast this
        omega
      have hLmono : Monotone (fun l => dzL (q l)) := by
        apply monotone_nat_of_le_succ
        intro l
        exact dzL_mono (by exact_mod_cast hmono l) (by exact_mod_cast (show (0:ℤ) ≤ q l by have := hq l; omega))
      have e1 : (Finset.Icc (-P) P).filter (fun j => dzL (q l1) ≤ |j|) =
          (Finset.Icc (-P) P).filter (fun j => dzL (q l1) ≤ |j| ∧ |j| < dzL (q k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by have := abs_le.mpr h1; omega⟩
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      rw [e1, dz_block_partition (fun l => dzL (q l)) hLmono _ _ l1 k hl1k]
      have hbl : ∀ l ∈ Finset.Ico l1 k,
          |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => dzL (q l) ≤ |j| ∧ |j| < dzL (q (l + 1))),
            Int.fract (u + β * j) / j| ≤ 1604 * (C * μ) ^ 2 * (Real.sqrt (q l))⁻¹ := by
        intro l hl
        have hlk := (Finset.mem_Ico.mp hl).2
        have := dz_block_bound q c l (C * μ) β u P (hq l) (hmono l) hG (hgrow l hlk) (hcop l)
          (happ l k hlk.le) hP
        simpa [div_eq_mul_inv, mul_assoc] using this
      calc _ ≤ ∑ l ∈ Finset.Ico l1 k, |∑ j ∈ (Finset.Icc (-P) P).filter
            (fun j => dzL (q l) ≤ |j| ∧ |j| < dzL (q (l + 1))), Int.fract (u + β * j) / j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.Ico l1 k, 1604 * (C * μ) ^ 2 * (Real.sqrt (q l))⁻¹ :=
            Finset.sum_le_sum hbl
        _ = 1604 * (C * μ) ^ 2 * ∑ i ∈ Finset.range (k - l1), (Real.sqrt (q (l1 + i)))⁻¹ := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_Ico_eq_sum_range]
        _ ≤ 1604 * (C * μ) ^ 2 * (8 * (Real.sqrt (q l1))⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact dz_inv_sqrt_sum (fun i => (q (l1 + i) : ℝ)) (k - l1)
              (fun i => by exact_mod_cast hq _)
              (fun i => by exact_mod_cast hmono _)
              (fun i => by
                have := h2 (l1 + i)
                have : (2 : ℝ) * q (l1 + i) ≤ q (l1 + (i + 2)) := by
                  exact_mod_cast (by simpa [Nat.add_assoc] using this)
                exact this)
        _ ≤ 12832 * C ^ 2 := by
            have hs2 : μ ^ 2 ≤ Real.sqrt (q l1) := by
              apply Real.le_sqrt_of_sq_le
              calc (μ ^ 2) ^ 2 = μ ^ 4 := by ring
                _ ≤ _ := hl1spec
            have hμ2 : 0 < μ ^ 2 := by positivity
            have : (Real.sqrt (q l1))⁻¹ ≤ (μ ^ 2)⁻¹ := inv_anti₀ hμ2 hs2
            have e : 1604 * (C * μ) ^ 2 * (8 * (μ ^ 2)⁻¹) = 12832 * C ^ 2 := by
              field_simp; ring
            calc _ ≤ 1604 * (C * μ) ^ 2 * (8 * (μ ^ 2)⁻¹) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
              _ = _ := e
    have hsplit := dz_annulus_split (Finset.Icc (-P) P) 1 (dzL (q l1)) (by omega)
      (fun j => Int.fract (u + β * j) / j)
    rw [hsplit]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (4 + 4 * C + 20 * μ) + 12832 * C ^ 2 := add_le_add hsmall hbig
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hμ (show (0:ℝ) ≤ 4 + 4 * C + 12832 * C ^ 2 by positivity)]

end HRTSym
end
end
