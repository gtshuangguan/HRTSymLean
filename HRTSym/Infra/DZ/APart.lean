module

public import Mathlib
public import HRTSym.Infra.DZ.Reindex
public import HRTSym.Infra.DZ.ReciprocalShift
public import HRTSym.Infra.DZ.Multiscale

public section
noncomputable section
namespace HRTSym

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hμ ht hαt hsepg hδ

/-- Pointwise bound of the ratio perturbation in terms of the offset. -/
lemma dz_z_offset (n : ℕ) (hn : n ∈ Finset.Icc 1 N) (hj : 1 ≤ |dzj N p x n|) :
    ‖dzz N p α x n‖ ≤ Real.pi / |(dzj N p x n : ℝ)| := by
  have hN0 : 0 < N := by omega
  have hNr : (100 : ℝ) < N := by exact_mod_cast hN
  have h1 := dz_z_bound N p hN0 α x δ hδ hsepg n
  have h2 := dzh_abs_le N p hN0 α t μ hμ ht hαt n hn
  have h3 := dzj_abs_lower N p x n
  have hjr : (1 : ℝ) ≤ |(dzj N p x n : ℝ)| := by
    have : ((1 : ℤ) : ℝ) ≤ ((|dzj N p x n| : ℤ) : ℝ) := by exact_mod_cast hj
    simpa using this
  have hμ0 : 0 < μ := by linarith
  have hNh : (N : ℝ) * |dzh N p α n| ≤ 1 := by
    calc (N : ℝ) * |dzh N p α n| ≤ N * (1 / (N * μ)) := by gcongr
      _ = 1 / μ := by field_simp
      _ ≤ 1 := by rw [div_le_one hμ0]; exact hμ
  have hpos : 0 < |(N : ℝ) * x - dzJrep N p x n| := by linarith
  calc ‖dzz N p α x n‖ ≤ (Real.pi / 2) * (N * |dzh N p α n|) / |(N : ℝ) * x - dzJrep N p x n| := h1
    _ ≤ (Real.pi / 2) * 1 / (|(dzj N p x n : ℝ)| / 2) := by
        apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_left hNh (by positivity)
    _ = Real.pi / |(dzj N p x n : ℝ)| := by field_simp

include hpq in
/-- Sum of squares over any set of indices with nonzero offsets. -/
theorem dz_sq_sum (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hj : ∀ n ∈ A, 1 ≤ |dzj N p x n|) :
    ∑ n ∈ A, ‖dzz N p α x n‖ ^ 2 ≤ Real.pi ^ 2 * ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := by
  have hN0 : 0 < N := by omega
  have hinj : Set.InjOn (dzj N p x) (A : Set ℕ) :=
    (dzj_inj N p q hN0 hpq x).mono (by exact_mod_cast hA)
  calc ∑ n ∈ A, ‖dzz N p α x n‖ ^ 2
      ≤ ∑ n ∈ A, Real.pi ^ 2 * (1 / ((dzj N p x n : ℤ) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        have h := dz_z_offset N p hN α t μ hμ ht hαt x δ hδ hsepg n (hA hn) (hj n hn)
        have hjr : (1 : ℝ) ≤ |(dzj N p x n : ℝ)| := by
          have : ((1 : ℤ) : ℝ) ≤ ((|dzj N p x n| : ℤ) : ℝ) := by exact_mod_cast hj n hn
          simpa using this
        have h0 := norm_nonneg (dzz N p α x n)
        calc ‖dzz N p α x n‖ ^ 2 ≤ (Real.pi / |(dzj N p x n : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ h0 h 2
          _ = Real.pi ^ 2 * (1 / ((dzj N p x n : ℤ) : ℝ) ^ 2) := by
              rw [div_pow, sq_abs]; ring
    _ = Real.pi ^ 2 * ∑ n ∈ A, (1 / ((dzj N p x n : ℤ) : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ = Real.pi ^ 2 * ∑ j ∈ A.image (dzj N p x), (1 / (j : ℝ) ^ 2) := by
        rw [Finset.sum_image hinj]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Summable.sum_le_tsum
        · intro j _; positivity
        · exact Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))

include hpq in
/-- Taylor expansion of one middle factor. -/
theorem dz_taylor_term (P0 : ℤ) (hP0 : 10 * P0 ≤ N) (n : ℕ) (hn : n ∈ Finset.Icc 1 N)
    (hj1 : 100 < |dzj N p x n|) (hj2 : |dzj N p x n| ≤ P0) :
    ‖dzz N p α x n + ((t * ((n : ℝ) / N) /
        (((N : ℝ) * x - round ((N : ℝ) * x)) - dzj N p x n) : ℝ) : ℂ)‖ ≤
      2 * Real.pi ^ 2 * Real.exp Real.pi / N := by
  have hN0 : 0 < N := by omega
  have hNr : (100 : ℝ) < N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hP0r : 10 * (P0 : ℝ) ≤ N := by exact_mod_cast hP0
  set J := dzJrep N p x n with hJ
  set y : ℝ := ((N : ℝ) * x - J) / N with hy
  set h := dzh N p α n with hh
  set θ := (N : ℝ) * x - round ((N : ℝ) * x) with hθ
  have hθ1 : |θ| ≤ 1 / 2 := dz_theta_abs N x
  have hjr1 : (101 : ℝ) ≤ |(dzj N p x n : ℝ)| := by
    have : ((101 : ℤ) : ℝ) ≤ ((|dzj N p x n| : ℤ) : ℝ) := by exact_mod_cast (by omega : (101 : ℤ) ≤ |dzj N p x n|)
    simpa using this
  have hjr2 : |(dzj N p x n : ℝ)| ≤ P0 := by
    have : ((|dzj N p x n| : ℤ) : ℝ) ≤ (P0 : ℝ) := by exact_mod_cast hj2
    simpa using this
  have hdist := dz_dist_theta N p x n
  have hlow := dzj_abs_lower N p x n
  have hab : |(N : ℝ) * x - J| ≤ 1 / 2 + P0 := by
    rw [hdist]
    calc _ ≤ |θ| + |(dzj N p x n : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hlow' : 100 ≤ |(N : ℝ) * x - J| := by linarith
  have hy1 : |y| = |(N : ℝ) * x - J| / N := by
    rw [hy, abs_div, abs_of_pos hNp]
  have hylow : 100 / (N : ℝ) ≤ |y| := by
    rw [hy1]; exact div_le_div_of_nonneg_right hlow' hNp.le
  have hyne : y ≠ 0 := by
    intro h0; rw [h0] at hylow; simp at hylow
    have : 0 < 100 / (N : ℝ) := by positivity
    linarith
  have hylt : |y| < 1 / 2 := by
    rw [hy1, div_lt_iff₀ hNp]; nlinarith
  have hhle : |h| ≤ 1 / N := dzh_abs_le' N p hN0 α t μ hμ ht hαt n hn
  have hh2 : |h| ≤ 1 / 2 := by
    refine hhle.trans ?_
    rw [div_le_div_iff₀ hNp (by norm_num)]; linarith
  have hT := dz_factor_taylor h y hh2 hylt hyne
  have he : e y = e (x - (n : ℝ) * p / N) := dz_e_ystar N p hN0 x n
  have hz : dzz N p α x n = (1 - e h) / (e y - 1) := by
    rw [dzz_eq, he]
  have hhy : h / y = t * ((n : ℝ) / N) / (θ - dzj N p x n) := by
    have hd : (N : ℝ) * x - J = θ - dzj N p x n := by
      rw [hθ, dzj_eq]; push_cast; ring
    have hy' : y = (θ - dzj N p x n) / N := by rw [hy, hd]
    have hne : θ - (dzj N p x n : ℝ) ≠ 0 := by
      intro h0; rw [hd] at hab hlow'; rw [h0] at hlow'; norm_num at hlow'
    rw [hy', hh, dzh_eq N p hN0 α t hαt n]
    field_simp
  rw [hz, ← hhy]
  refine hT.trans ?_
  have hpi := Real.pi_pos
  have hexp := Real.exp_pos Real.pi
  have hhn : 0 ≤ |h| := abs_nonneg h
  have hbound1 : ((2 * Real.pi * |h|) ^ 2 * Real.exp Real.pi) / (4 * |y|) ≤
      Real.pi ^ 2 * Real.exp Real.pi / N := by
    have hy4 : 4 * (100 / (N : ℝ)) ≤ 4 * |y| := by linarith
    calc _ ≤ ((2 * Real.pi * (1 / N)) ^ 2 * Real.exp Real.pi) / (4 * (100 / (N : ℝ))) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hy4
          apply mul_le_mul_of_nonneg_right _ hexp.le
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left hhle (by positivity)
      _ = Real.pi ^ 2 * Real.exp Real.pi / (100 * N) := by field_simp; ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) hNp (by nlinarith)
  have hbound2 : 2 * Real.pi * |h| * ((Real.pi / 2) * Real.exp Real.pi) ≤
      Real.pi ^ 2 * Real.exp Real.pi / N := by
    calc _ ≤ 2 * Real.pi * (1 / N) * ((Real.pi / 2) * Real.exp Real.pi) := by gcongr
      _ = _ := by field_simp
  have : Real.pi ^ 2 * Real.exp Real.pi / N + Real.pi ^ 2 * Real.exp Real.pi / N =
      2 * Real.pi ^ 2 * Real.exp Real.pi / N := by ring
  linarith

end

/-- Removing the first hundred offsets from a multiscale sum. -/
lemma dz_tail_fract (P0 : ℤ) (u β K μ : ℝ)
    (hK : |∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 1 ≤ |j|),
      Int.fract (u + β * j) / j| ≤ K * μ) :
    |∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 100 < |j|),
      Int.fract (u + β * j) / j| ≤ K * μ + 2 * (1 + Real.log 100) := by
  have hsp := dz_annulus_split (Finset.Icc (-P0) P0) 1 101 (by norm_num)
    (fun j => Int.fract (u + β * j) / j)
  have e1 : (Finset.Icc (-P0) P0).filter (fun j => 101 ≤ |j|) =
      (Finset.Icc (-P0) P0).filter (fun j => 100 < |j|) := by
    ext j; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e1] at hsp
  have hsmall : |∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 1 ≤ |j| ∧ |j| < 101),
      Int.fract (u + β * j) / j| ≤ 2 * (1 + Real.log 100) := by
    have hsub : (Finset.Icc (-P0) P0).filter (fun j => 1 ≤ |j| ∧ |j| < 101) ⊆
        (Finset.Icc (-(100 : ℤ)) 100).filter (fun j => 1 ≤ |j|) := by
      intro j hj
      obtain ⟨_, h2, h3⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr (abs_le.mp (by omega)), h2⟩
    have h1 := dz_fract_sum_harm 100 (by norm_num) _ hsub (fun j => Int.fract (u + β * j))
      (fun j => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have h2 := dz_harm_log (Int.toNat 100) 100 (by norm_num) (by norm_num)
    simp only [show (100 : ℤ).toNat = 100 from rfl] at h1 h2
    linarith
  have : ∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 100 < |j|),
      Int.fract (u + β * j) / j =
      (∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 1 ≤ |j|), Int.fract (u + β * j) / j) -
      ∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => 1 ≤ |j| ∧ |j| < 101),
        Int.fract (u + β * j) / j := by
    rw [hsp]; ring
  rw [this]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add hK hsmall

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

lemma dz_mult_card (P0 : ℤ) (hP0 : 10 * P0 ≤ N) (hN : 100 < N)
    (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1) (j0 : ℤ) :
    (((Finset.Icc (-P0) P0).filter (fun j => 100 < |j|)).filter
      (fun j => (N : ℤ) ∣ (q : ℤ) * (j0 + j))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have key : ∀ j : ℤ, (N : ℤ) ∣ (q : ℤ) * (j0 + j) → (N : ℤ) ∣ j0 + j := by
    intro j hj
    have h1 : (N : ℤ) ∣ (p : ℤ) * ((q : ℤ) * (j0 + j)) := dvd_mul_of_dvd_right hj _
    have h2 : (N : ℤ) ∣ ((p : ℤ) * q - 1) * (j0 + j) := dvd_mul_of_dvd_left hpq _
    have : j0 + j = (p : ℤ) * ((q : ℤ) * (j0 + j)) - ((p : ℤ) * q - 1) * (j0 + j) := by ring
    rw [this]; exact dvd_sub h1 h2
  have hd : (N : ℤ) ∣ a - b := by
    have := dvd_sub (key a ha'.2) (key b hb'.2)
    have e : j0 + a - (j0 + b) = a - b := by ring
    rwa [e] at this
  have haa := abs_le.mp (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha'.1).1) : |a| ≤ P0)
  have hbb := abs_le.mp (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hb'.1).1) : |b| ≤ P0)
  have hlt : |a - b| < N := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

end

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hpq hμ ht hαt hsepg hδ

/-- The main-term sum of the middle range, in reindexed form. -/
theorem dz_main_sum (K : ℝ)
    (hK : ∀ u : ℝ, |∑ j ∈ (Finset.Icc (-((N : ℤ) / 10)) ((N : ℤ) / 10)).filter
        (fun j => 1 ≤ |j|), Int.fract (u + ((q : ℝ) / N) * j) / j| ≤ K * μ) :
    |∑ n ∈ (Finset.Icc 1 N).filter
        (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ (N : ℤ) / 10),
      t * ((n : ℝ) / N) / (((N : ℝ) * x - round ((N : ℝ) * x)) - dzj N p x n)| ≤
      K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1 := by
  have hN0 : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have hμ0 : 0 < μ := by linarith
  set P0 : ℤ := (N : ℤ) / 10 with hP0def
  have hP0 : 10 * P0 ≤ N := by omega
  set j0 : ℤ := round ((N : ℝ) * x) with hj0
  set θ : ℝ := (N : ℝ) * x - j0 with hθ
  have hθ1 : |θ| ≤ 1 / 2 := dz_theta_abs N x
  set T0 := ∑' j : ℤ, 1 / (j : ℝ) ^ 2 with hT0
  set Aj := (Finset.Icc (-P0) P0).filter (fun j => 100 < |j|) with hAj
  rw [dz_reindex N p q hN hpq x P0 100 hP0 (fun n =>
    t * ((n : ℝ) / N) / (θ - dzj N p x n))]
  -- pointwise decomposition
  set u : ℝ := (q : ℝ) * j0 / N with hu
  set β : ℝ := (q : ℝ) / N with hβ
  set fr : ℤ → ℝ := fun j => Int.fract (u + β * j) with hfr
  set ε : ℤ → ℝ := fun j => if (N : ℤ) ∣ (q : ℤ) * (j0 + j) then 1 else 0 with hε
  set d : ℤ → ℝ := fun j => ((j : ℝ) - θ)⁻¹ - (j : ℝ)⁻¹ with hd
  have hpt : ∀ j ∈ Aj, t * (((dzNOf N q (j0 + j) : ℕ) : ℝ) / N) /
      (θ - dzj N p x (dzNOf N q (j0 + j))) =
      -t * (fr j / j) - t * (fr j * d j) + t * (ε j / (θ - j)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have hjP : |j| ≤ P0 := abs_le.mpr (Finset.mem_Icc.mp hj1)
    rw [dz_dzj_NOf N p q hN hpq x P0 hP0 j hjP, dz_weight N q hN0 (j0 + j)]
    have hfr' : Int.fract ((q : ℝ) * ((j0 + j : ℤ) : ℝ) / N) = fr j := by
      simp only [hfr]; congr 1; rw [hu, hβ]; push_cast; ring
    rw [hfr']
    have hjr : (101 : ℝ) ≤ |(j : ℝ)| := by
      have : ((101 : ℤ) : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast (by omega : (101 : ℤ) ≤ |j|)
      simpa using this
    have hj0' : (j : ℝ) ≠ 0 := by intro h; rw [h] at hjr; simp at hjr; linarith
    have hjθ : (j : ℝ) - θ ≠ 0 := by
      intro h
      have : |(j : ℝ)| ≤ |θ| := by
        have : (j : ℝ) = θ := by linarith
        rw [this]
      linarith
    have hθj : θ - (j : ℝ) ≠ 0 := by intro h; apply hjθ; linarith
    simp only [hd, hε]
    split_ifs <;> field_simp <;> ring
  rw [Finset.sum_congr rfl hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  -- bounds
  have b1 : |∑ j ∈ Aj, fr j / j| ≤ K * μ + 2 * (1 + Real.log 100) :=
    dz_tail_fract P0 u β K μ (hK u)
  have b2 : |∑ j ∈ Aj, fr j * d j| ≤ T0 := by
    calc _ ≤ ∑ j ∈ Aj, |fr j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Aj, 1 / (j : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        have hjr : (1 : ℝ) ≤ |(j : ℝ)| := by
          have : ((1 : ℤ) : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ |j|)
          simpa using this
        rw [abs_mul]
        have hf0 : |fr j| ≤ 1 := by
          rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
        calc |fr j| * |d j| ≤ 1 * |d j| := by gcongr
          _ = |d j| := one_mul _
          _ ≤ 1 / (j : ℝ) ^ 2 := dz_reciprocal_shift _ θ hjr hθ1
      _ ≤ T0 := by
        apply Summable.sum_le_tsum
        · intro j _; positivity
        · exact Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  have b3 : |∑ j ∈ Aj, ε j / (θ - j)| ≤ 1 := by
    have hsum : ∑ j ∈ Aj, ε j / (θ - j) =
        ∑ j ∈ Aj.filter (fun j => (N : ℤ) ∣ (q : ℤ) * (j0 + j)), 1 / (θ - j) := by
      rw [Finset.sum_filter (s := Aj)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hε]
      split_ifs <;> simp
    rw [hsum]
    have hcard := dz_mult_card N p q P0 hP0 hN hpq j0
    calc _ ≤ ∑ j ∈ Aj.filter (fun j => (N : ℤ) ∣ (q : ℤ) * (j0 + j)), |1 / (θ - (j : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Aj.filter (fun j => (N : ℤ) ∣ (q : ℤ) * (j0 + j)), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hjr : (101 : ℝ) ≤ |(j : ℝ)| := by
            have : ((101 : ℤ) : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast (by omega : (101 : ℤ) ≤ |j|)
            simpa using this
          have h2 : 100 ≤ |θ - (j : ℝ)| := by
            have h4 := abs_sub_abs_le_abs_sub (j : ℝ) θ
            have h5 := abs_sub_comm (j : ℝ) θ
            linarith
          rw [abs_div, abs_one, div_le_one (by linarith)]; linarith
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  have htm : |t| = 1 / μ := by field_simp; linarith
  have hfin : |-t * (∑ j ∈ Aj, fr j / j) - t * (∑ j ∈ Aj, fr j * d j) +
      t * (∑ j ∈ Aj, ε j / (θ - j))| ≤
      |t| * (K * μ + 2 * (1 + Real.log 100)) + |t| * T0 + |t| * 1 := by
    calc _ ≤ |-t * (∑ j ∈ Aj, fr j / j) - t * (∑ j ∈ Aj, fr j * d j)| +
          |t * (∑ j ∈ Aj, ε j / (θ - j))| := abs_add_le _ _
      _ ≤ (|-t * (∑ j ∈ Aj, fr j / j)| + |t * (∑ j ∈ Aj, fr j * d j)|) +
          |t * (∑ j ∈ Aj, ε j / (θ - j))| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by
        simp only [abs_mul, abs_neg]
        gcongr
  refine hfin.trans ?_
  rw [htm]
  have hK0 : 0 ≤ 2 * (1 + Real.log 100) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 100 by norm_num); linarith
  have hT00 : 0 ≤ T0 := tsum_nonneg (fun j => by positivity)
  have e : 1 / μ * (K * μ + 2 * (1 + Real.log 100)) + 1 / μ * T0 + 1 / μ * 1 =
      K + (2 * (1 + Real.log 100) + T0 + 1) / μ := by field_simp; ring
  rw [e]
  have : (2 * (1 + Real.log 100) + T0 + 1) / μ ≤ 2 * (1 + Real.log 100) + T0 + 1 := by
    rw [div_le_iff₀ hμ0]; nlinarith
  linarith

end

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hpq hμ ht hαt hsepg hδ

/-- The complex sum of the middle perturbations is bounded. -/
theorem dz_A_sum (K : ℝ)
    (hK : ∀ u : ℝ, |∑ j ∈ (Finset.Icc (-((N : ℤ) / 10)) ((N : ℤ) / 10)).filter
        (fun j => 1 ≤ |j|), Int.fract (u + ((q : ℝ) / N) * j) / j| ≤ K * μ) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter
        (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ (N : ℤ) / 10),
      dzz N p α x n‖ ≤
      2 * Real.pi ^ 2 * Real.exp Real.pi +
        (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1) := by
  have hN0 : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  set P0 : ℤ := (N : ℤ) / 10 with hP0def
  have hP0 : 10 * P0 ≤ N := by omega
  set A := (Finset.Icc 1 N).filter
    (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ P0) with hA
  set θ : ℝ := (N : ℝ) * x - round ((N : ℝ) * x) with hθ
  set H : ℕ → ℝ := fun n => t * ((n : ℝ) / N) / (θ - dzj N p x n) with hH
  have hS := dz_main_sum N p q hN hpq α t μ hμ ht hαt x δ hδ hsepg K hK
  have hT : ‖∑ n ∈ A, (dzz N p α x n + ((H n : ℝ) : ℂ))‖ ≤
      2 * Real.pi ^ 2 * Real.exp Real.pi := by
    calc _ ≤ ∑ n ∈ A, ‖dzz N p α x n + ((H n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ A, 2 * Real.pi ^ 2 * Real.exp Real.pi / N := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1, hn2, hn3⟩ := Finset.mem_filter.mp hn
        exact dz_taylor_term N p q hN hpq α t μ hμ ht hαt x δ hδ hsepg P0 hP0 n hn1 hn2 hn3
      _ = (A.card : ℝ) * (2 * Real.pi ^ 2 * Real.exp Real.pi / N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (2 * Real.pi ^ 2 * Real.exp Real.pi / N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : A.card ≤ N := by
          calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = N := by simp
        exact_mod_cast this
      _ = _ := by field_simp
  have hsplit : ∑ n ∈ A, dzz N p α x n =
      ∑ n ∈ A, (dzz N p α x n + ((H n : ℝ) : ℂ)) - (((∑ n ∈ A, H n : ℝ)) : ℂ) := by
    rw [Finset.sum_add_distrib, Complex.ofReal_sum]; ring
  rw [hsplit]
  calc _ ≤ ‖∑ n ∈ A, (dzz N p α x n + ((H n : ℝ) : ℂ))‖ + ‖(((∑ n ∈ A, H n : ℝ)) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add hT hS

end

end HRTSym
end
end
