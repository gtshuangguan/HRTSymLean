module

public import Mathlib
public import HRTSym.Infra.DZ.APart
public import HRTSym.Infra.DZ.NearFactors
public import HRTSym.Infra.DZ.Benchmark

public section
noncomputable section
namespace HRTSym

lemma dz_e_add_int (y : ℝ) (m : ℤ) : e (y + m) = e y := by
  have := dz_e_sub_int y (-m)
  simpa using this

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepα : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) * α))
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hpq hμ ht hαt hsepα hsepg hδ

theorem dz_near_part :
    (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 ≤
      ∏ n ∈ (Finset.Icc 1 N).filter (fun n => |dzj N p x n| ≤ 100),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ ∧
    (∏ n ∈ (Finset.Icc 1 N).filter (fun n => |dzj N p x n| ≤ 100),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) ≤
      (max 1 ((2 * Real.pi * (101 + 1)) / (4 * δ))) ^ 201 := by
  have hN0 : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  set s := (Finset.Icc 1 N).filter (fun n => |dzj N p x n| ≤ 100) with hs
  set r : ℕ → ℤ := fun n => round (x - (n : ℝ) * p / N) with hr
  have hcard : s.card ≤ 201 := by
    have hinj : Set.InjOn (dzj N p x) (s : Set ℕ) :=
      (dzj_inj N p q hN0 hpq x).mono (by
        intro n hn; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1)
    have := Finset.card_le_card_of_injOn (dzj N p x) (t := Finset.Icc (-100 : ℤ) 100)
      (by
        intro n hn
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp this))) hinj
    simpa using this
  have hmain := dz_near_product_ratio s 201 x (fun n : ℕ => α * n + r n)
    (fun n : ℕ => (n : ℝ) * p / N + r n) δ N 101 hδ hNp (by norm_num) hcard
    (by
      intro n hn
      have := hsepα n (Finset.mem_filter.mp hn).1
      have e : x - (α * n + r n) = (x - (n : ℝ) * α) - r n := by ring
      rw [e, dz_distInt_sub_int]; exact this)
    (by
      intro n hn
      have := dz_grid_sep_perm N p hN0 x δ hsepg n
      have e : x - ((n : ℝ) * p / N + r n) = (x - (n : ℝ) * p / N) - r n := by ring
      rw [e, dz_distInt_sub_int]; exact this)
    (by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have hd := dzJrep_dist N p hN0 x n
      have hl := dz_dist_theta N p x n
      have h1 := dz_theta_abs N x
      have hj : |(dzj N p x n : ℝ)| ≤ 100 := by
        have : ((|dzj N p x n| : ℤ) : ℝ) ≤ ((100 : ℤ) : ℝ) := by exact_mod_cast hn2
        simpa using this
      have hdn : N * distInt (x - (n : ℝ) * p / N) ≤ 101 := by
        rw [← hd, hl]
        calc _ ≤ |(N : ℝ) * x - round ((N : ℝ) * x)| + |(dzj N p x n : ℝ)| := abs_sub _ _
          _ ≤ 101 := by linarith
      have e : |x - ((n : ℝ) * p / N + r n)| = distInt (x - (n : ℝ) * p / N) := by
        unfold distInt; rw [hr]; congr 1; ring
      rw [e, le_div_iff₀ hNp]; linarith)
    (by
      intro n hn
      have h := dzh_abs_le' N p hN0 α t μ hμ ht hαt n (Finset.mem_filter.mp hn).1
      have e : α * n + r n - ((n : ℝ) * p / N + r n) = dzh N p α n := by
        rw [dzh_def]; ring
      rw [e]; exact h)
  have hrew : ∀ n ∈ s, ‖e x - e ((fun n : ℕ => α * n + r n) n)‖ /
      ‖e x - e ((fun n : ℕ => (n : ℝ) * p / N + r n) n)‖ =
      ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ := by
    intro n _
    simp only [dz_e_add_int]
  rw [Finset.prod_congr rfl hrew] at hmain
  exact hmain

end

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hμ ht hαt hsepg hδ

theorem dz_far_part :
    Real.exp (-27) ≤ ∏ n ∈ (Finset.Icc 1 N).filter (fun n => 100 < |dzj N p x n| ∧ (N : ℤ) / 10 < |dzj N p x n|),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ ∧
    (∏ n ∈ (Finset.Icc 1 N).filter (fun n => 100 < |dzj N p x n| ∧ (N : ℤ) / 10 < |dzj N p x n|),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) ≤ Real.exp 27 := by
  have hN0 : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNr : (100 : ℝ) < N := by exact_mod_cast hN
  set F := (Finset.Icc 1 N).filter (fun n => 100 < |dzj N p x n| ∧ (N : ℤ) / 10 < |dzj N p x n|) with hF
  have hμ0 : 0 < μ := by linarith
  have hz : ∀ n ∈ F, ‖dzz N p α x n‖ ≤ 18 / N := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    have h1 := dz_z_bound N p hN0 α x δ hδ hsepg n
    have h2 := dzh_abs_le N p hN0 α t μ hμ ht hαt n hn1
    have h3 := dzj_abs_lower N p x n
    have hNh : (N : ℝ) * |dzh N p α n| ≤ 1 := by
      calc (N : ℝ) * |dzh N p α n| ≤ N * (1 / (N * μ)) := by gcongr
        _ = 1 / μ := by field_simp
        _ ≤ 1 := by rw [div_le_one hμ0]; exact hμ
    have hj : ((N : ℤ) / 10 + 1 : ℤ) ≤ |dzj N p x n| := by omega
    have hjr : (((N : ℤ) / 10 + 1 : ℤ) : ℝ) ≤ |(dzj N p x n : ℝ)| := by
      have : (((N : ℤ) / 10 + 1 : ℤ) : ℝ) ≤ ((|dzj N p x n| : ℤ) : ℝ) := by exact_mod_cast hj
      simpa using this
    have hP0 : (10 : ℝ) * (((N : ℤ) / 10 : ℤ) : ℝ) ≥ N - 9 := by
      have : (10 : ℤ) * ((N : ℤ) / 10) ≥ N - 9 := by omega
      exact_mod_cast this
    push_cast at hjr
    have hlow : (N : ℝ) / 11 ≤ |(N : ℝ) * x - dzJrep N p x n| := by
      have : (((N : ℤ) / 10 : ℤ) : ℝ) = (((N : ℤ) / 10 : ℤ) : ℝ) := rfl
      nlinarith
    have hpos : 0 < |(N : ℝ) * x - dzJrep N p x n| := lt_of_lt_of_le (by positivity) hlow
    calc ‖dzz N p α x n‖ ≤ (Real.pi / 2) * (N * |dzh N p α n|) / |(N : ℝ) * x - dzJrep N p x n| := h1
      _ ≤ (Real.pi / 2) * 1 / ((N : ℝ) / 11) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hlow
          exact mul_le_mul_of_nonneg_left hNh (by positivity)
      _ = (11 * Real.pi / 2) / N := by field_simp
      _ ≤ 18 / N := by
          apply div_le_div_of_nonneg_right _ hNp.le
          have := Real.pi_lt_d2; linarith
  have hz2 : ∀ n ∈ F, ‖dzz N p α x n‖ ≤ 1 / 2 := by
    intro n hn
    refine (hz n hn).trans ?_
    rw [div_le_div_iff₀ hNp (by norm_num)]; linarith
  have hsum : ∑ n ∈ F, ‖dzz N p α x n‖ ≤ 18 := by
    calc _ ≤ ∑ n ∈ F, (18 : ℝ) / N := Finset.sum_le_sum hz
      _ = (F.card : ℝ) * (18 / N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (18 / N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : F.card ≤ N := by
          calc F.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = N := by simp
        exact_mod_cast this
      _ = 18 := by field_simp
  have hrat : ∀ n ∈ F, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ =
      ‖1 + dzz N p α x n‖ := fun n hn =>
    dz_ratio_eq N p hN0 α x δ hδ hsepg n (Finset.mem_filter.mp hn).1
  rw [Finset.prod_congr rfl hrat]
  have hfp := dz_far_product F (fun n => dzz N p α x n) hz2
  constructor
  · refine le_trans (Real.exp_le_exp.mpr ?_) hfp.1
    nlinarith
  · refine hfp.2.trans (Real.exp_le_exp.mpr ?_)
    nlinarith

end

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hpq hμ ht hαt hsepg hδ

theorem dz_mid_part (K : ℝ)
    (hK : ∀ u : ℝ, |∑ j ∈ (Finset.Icc (-((N : ℤ) / 10)) ((N : ℤ) / 10)).filter
        (fun j => 1 ≤ |j|), Int.fract (u + ((q : ℝ) / N) * j) / j| ≤ K * μ) :
    Real.exp (-(Real.pi ^ 2 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) +
        (2 * Real.pi ^ 2 * Real.exp Real.pi +
          (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1)))) ≤
      ∏ n ∈ (Finset.Icc 1 N).filter
          (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ (N : ℤ) / 10),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ ∧
    (∏ n ∈ (Finset.Icc 1 N).filter
          (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ (N : ℤ) / 10),
        ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) ≤
      Real.exp (Real.pi ^ 2 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) +
        (2 * Real.pi ^ 2 * Real.exp Real.pi +
          (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1))) := by
  have hN0 : 0 < N := by omega
  set A := (Finset.Icc 1 N).filter
    (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ (N : ℤ) / 10) with hA
  have hAsub : A ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hj1 : ∀ n ∈ A, 1 ≤ |dzj N p x n| := by
    intro n hn; have := (Finset.mem_filter.mp hn).2.1; omega
  have hz : ∀ n ∈ A, ‖dzz N p α x n‖ ≤ 1 / 10 := by
    intro n hn
    obtain ⟨hn1, hn2, hn3⟩ := Finset.mem_filter.mp hn
    have h := dz_z_offset N p hN α t μ hμ ht hαt x δ hδ hsepg n hn1 (by omega)
    have hjr : (101 : ℝ) ≤ |(dzj N p x n : ℝ)| := by
      have : ((101 : ℤ) : ℝ) ≤ ((|dzj N p x n| : ℤ) : ℝ) := by exact_mod_cast (by omega : (101 : ℤ) ≤ |dzj N p x n|)
      simpa using this
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := Real.pi_lt_d2; nlinarith
  have hsq := dz_sq_sum N p q hN hpq α t μ hμ ht hαt x δ hδ hsepg A hAsub hj1
  have hW := dz_A_sum N p q hN hpq α t μ hμ ht hαt x δ hδ hsepg K hK
  have hexp := dz_product_exp A (fun n => dzz N p α x n) hz
  have hrat : ∀ n ∈ A, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ =
      ‖1 + dzz N p α x n‖ := fun n hn =>
    dz_ratio_eq N p hN0 α x δ hδ hsepg n (Finset.mem_filter.mp hn).1
  rw [Finset.prod_congr rfl hrat]
  set w := ∑ n ∈ A, dzz N p α x n with hw
  set S2 := ∑ n ∈ A, ‖dzz N p α x n‖ ^ 2 with hS2
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hnexp : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => by positivity)
  set T0 := ∑' j : ℤ, 1 / (j : ℝ) ^ 2
  have hlo : -(‖w‖) ≤ w.re := by linarith [(abs_le.mp hre).1]
  have hhi : w.re ≤ ‖w‖ := (abs_le.mp hre).2
  constructor
  · refine le_trans ?_ hexp.1
    rw [hnexp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  · refine hexp.2.trans ?_
    rw [hnexp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith

end

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)
  (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1) (hαt : α = p / N + t / N ^ 2)
  (x δ : ℝ) (hδ : 0 < δ)
  (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxδ : δ ≤ distInt x)
  (hsepα : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) * α))
  (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))

include hN hpq hμ ht hαt hδ hx hxδ hsepα hsepg

/-- The assembled two-sided bound, with explicit constants. -/
theorem dz_assembly (K : ℝ)
    (hK : ∀ u : ℝ, |∑ j ∈ (Finset.Icc (-((N : ℤ) / 10)) ((N : ℤ) / 10)).filter
        (fun j => 1 ≤ |j|), Int.fract (u + ((q : ℝ) / N) * j) / j| ≤ K * μ) :
    (4 * δ) * (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 *
      Real.exp (-(Real.pi ^ 2 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) +
        (2 * Real.pi ^ 2 * Real.exp Real.pi +
          (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1)))) *
      Real.exp (-27) ≤ ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ∧
    ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ ≤
      2 * (max 1 ((2 * Real.pi * (101 + 1)) / (4 * δ))) ^ 201 *
      Real.exp (Real.pi ^ 2 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) +
        (2 * Real.pi ^ 2 * Real.exp Real.pi +
          (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1))) *
      Real.exp 27 := by
  have hN0 : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  set f : ℕ → ℝ := fun n => ‖e x - e (α * (n : ℝ))‖ with hf
  set g : ℕ → ℝ := fun n => ‖e x - e ((n : ℝ) * p / N)‖ with hg
  have hcop : p.Coprime N := by
    obtain ⟨s, hs⟩ := hpq
    have : IsCoprime (p : ℤ) (N : ℤ) := ⟨q, -s, by linarith⟩
    exact Nat.isCoprime_iff_coprime.mp this
  have hB := dz_benchmark p N hN0 hcop x δ hx hxδ hsepg
  have hgpos : ∀ n ∈ Finset.Icc 1 N, 0 < g n := by
    intro n hn
    have := dz_chord_lower x ((n : ℝ) * p / N)
    have hd : 0 < distInt (x - (n : ℝ) * p / N) :=
      lt_of_lt_of_le (by positivity) (dz_grid_sep_perm N p hN0 x δ hsepg n)
    simp only [hg]; linarith
  have hprod : ∏ n ∈ Finset.Icc 1 N, f n =
      (∏ n ∈ Finset.Icc 1 N, g n) * ∏ n ∈ Finset.Icc 1 N, (f n / g n) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n hn
    rw [mul_div_cancel₀ _ (hgpos n hn).ne']
  -- the three-way split of the ratio product
  set P0 : ℤ := (N : ℤ) / 10 with hP0
  set Rn := (Finset.Icc 1 N).filter (fun n => |dzj N p x n| ≤ 100) with hRn
  set RA := (Finset.Icc 1 N).filter (fun n => 100 < |dzj N p x n| ∧ |dzj N p x n| ≤ P0) with hRA
  set RF := (Finset.Icc 1 N).filter (fun n => 100 < |dzj N p x n| ∧ P0 < |dzj N p x n|) with hRF
  have hsplit : ∏ n ∈ Finset.Icc 1 N, (f n / g n) =
      (∏ n ∈ Rn, (f n / g n)) * (∏ n ∈ RA, (f n / g n)) * ∏ n ∈ RF, (f n / g n) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 N)
      (fun n => |dzj N p x n| ≤ 100) (fun n => f n / g n)
    have h2 := Finset.prod_filter_mul_prod_filter_not
      ((Finset.Icc 1 N).filter (fun n => ¬ |dzj N p x n| ≤ 100))
      (fun n => |dzj N p x n| ≤ P0) (fun n => f n / g n)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : (Finset.Icc 1 N).filter (fun n => ¬ |dzj N p x n| ≤ 100 ∧ |dzj N p x n| ≤ P0) = RA := by
      ext n; simp only [hRA, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
    have e2 : (Finset.Icc 1 N).filter (fun n => ¬ |dzj N p x n| ≤ 100 ∧ ¬ |dzj N p x n| ≤ P0) = RF := by
      ext n; simp only [hRF, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩
    rw [e1, e2] at h2
    rw [← h1, ← h2]; ring
  obtain ⟨n1, n2⟩ := dz_near_part N p q hN hpq α t μ hμ ht hαt x δ hδ hsepα hsepg
  obtain ⟨a1, a2⟩ := dz_mid_part N p q hN hpq α t μ hμ ht hαt x δ hδ hsepg K hK
  obtain ⟨f1, f2⟩ := dz_far_part N p hN α t μ hμ ht hαt x δ hδ hsepg
  have hrewN : ∏ n ∈ Rn, (f n / g n) = ∏ n ∈ Rn, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ := rfl
  have hrewA : ∏ n ∈ RA, (f n / g n) = ∏ n ∈ RA, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ := rfl
  have hrewF : ∏ n ∈ RF, (f n / g n) = ∏ n ∈ RF, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ := rfl
  have hP : ∏ n ∈ Finset.Icc 1 N, ‖e x - e (α * (n : ℝ))‖ = (∏ n ∈ Finset.Icc 1 N, g n) *
      ((∏ n ∈ Rn, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) *
        (∏ n ∈ RA, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) *
        ∏ n ∈ RF, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖) := by
    rw [← hsplit]; exact hprod
  rw [hP]
  obtain ⟨hB1, hB2⟩ := hB
  set Rn' := ∏ n ∈ Rn, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖
  set RA' := ∏ n ∈ RA, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖
  set RF' := ∏ n ∈ RF, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖
  set G := ∏ n ∈ Finset.Icc 1 N, g n
  have hm1 : 0 ≤ (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 := by positivity
  have hG0 : 0 ≤ 4 * δ := by positivity
  constructor
  · have l1 : (4 * δ) * (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 ≤ G * Rn' :=
      mul_le_mul hB1 n1 hm1 (le_trans hG0 hB1)
    have l2 : (4 * δ) * (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 *
        Real.exp (-(Real.pi ^ 2 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) +
          (2 * Real.pi ^ 2 * Real.exp Real.pi +
            (K + 2 * (1 + Real.log 100) + (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 1)))) ≤
        G * Rn' * RA' :=
      mul_le_mul l1 a1 (Real.exp_pos _).le (le_trans (mul_nonneg hG0 hm1) l1)
    have l3 := mul_le_mul l2 f1 (Real.exp_pos _).le
      (le_trans (mul_nonneg (mul_nonneg hG0 hm1) (Real.exp_pos _).le) l2)
    calc _ ≤ G * Rn' * RA' * RF' := l3
      _ = _ := by ring
  · have u1 : G * Rn' ≤ 2 * (max 1 ((2 * Real.pi * (101 + 1)) / (4 * δ))) ^ 201 :=
      mul_le_mul hB2 n2 (by
        have : 0 ≤ ∏ n ∈ Rn, ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ :=
          le_trans hm1 n1
        exact this) (by norm_num)
    have hRn0 : 0 ≤ Rn' := le_trans hm1 n1
    have hRA0 : 0 ≤ RA' := le_trans (Real.exp_pos _).le a1
    have u2 := mul_le_mul u1 a2 hRA0 (by positivity)
    have u3 := mul_le_mul u2 f2 (le_trans (Real.exp_pos _).le f1) (by positivity)
    calc _ = G * Rn' * RA' * RF' := by ring
      _ ≤ _ := u3

end

end HRTSym
end
end
