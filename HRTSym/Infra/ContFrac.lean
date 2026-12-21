module

public import Mathlib
public import HRTSym.Infra.DZ.Continuants

public section

namespace HRTSym

/-- The denominator of the `k`th real continued-fraction convergent. -/
noncomputable def N (α : ℝ) (k : ℕ) : ℕ := (α.convergent k).den

/-- The numerator of the `k`th real continued-fraction convergent. -/
noncomputable def p (α : ℝ) (k : ℕ) : ℤ := (α.convergent k).num

theorem w3_N_pos (α : ℝ) (k : ℕ) : 0 < N α k := by
  exact Rat.den_pos _

theorem w3_convergent_eq_convs (α : ℝ) (k : ℕ) :
    (α.convergent k : ℝ) = (GenContFract.of α).convs k := by
  symm
  exact Real.convs_eq_convergent α k

theorem w3_abs_sub_convergent_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |α - (α.convergent k : ℝ)| ≤
      1 / ((GenContFract.of α).dens k * (GenContFract.of α).dens (k + 1)) := by
  rw [w3_convergent_eq_convs α k]
  exact GenContFract.abs_sub_convs_le (dz_cf_not_terminated _ hα k)

theorem w3_convergent_fract (α : ℝ) (k : ℕ) :
    (Int.fract α).convergent k = α.convergent k - (⌊α⌋ : ℚ) := by
  induction k generalizing α with
  | zero => simp [Real.convergent_zero, Int.floor_fract]
  | succ k ih =>
      simp only [Real.convergent_succ, Int.fract_fract, Int.floor_fract]
      ring

theorem w3_den_add_int (q : ℚ) (m : ℤ) :
    ((m : ℚ) + q).den = q.den := by
  have hcop : (q.num + m * (q.den : ℤ)).natAbs.Coprime q.den := by
    simpa only [Int.natAbs_natCast, add_comm] using
      (Int.isCoprime_iff_nat_coprime.mp <| q.isCoprime_num_den.add_mul_right_left m)
  have hcop' : (m * (q.den : ℤ) + q.num * 1).natAbs.Coprime q.den := by
    simpa only [mul_one, add_comm] using hcop
  simp only [mul_one] at hcop'
  rw [Rat.den_add, Rat.den_intCast, Rat.num_intCast]
  norm_num
  rw [Nat.Coprime.gcd_eq_one hcop']
  simp

theorem w3_den_sub_int (q : ℚ) (m : ℤ) :
    (q - (m : ℚ)).den = q.den := by
  have h := w3_den_add_int q (-m)
  simpa using h

theorem w3_fract_den_invariant (α : ℝ) (k : ℕ) :
    N (Int.fract α) k = N α k := by
  simp only [N, w3_convergent_fract]
  exact w3_den_sub_int _ _

theorem w3_convergent_den_fract (α : ℝ) (k : ℕ) :
    ((Int.fract α).convergent k).den = (α.convergent k).den :=
  w3_fract_den_invariant α k

theorem w3_conts_int {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ a b : ℤ, ((GenContFract.of α).conts k).a = (a : ℝ) ∧
      ((GenContFract.of α).conts k).b = (b : ℝ) := by
  let g := GenContFract.of α
  have hget (n : ℕ) : ∃ gp, g.s.get? n = some gp := by
    have hnot : ¬ g.TerminatedAt n := dz_cf_not_terminated _ hα n
    have hsne : g.s.get? n ≠ none := by
      intro he
      exact hnot ((GenContFract.terminatedAt_iff_s_none).2 he)
    exact Option.ne_none_iff_exists'.mp hsne
  have hcoeff (n : ℕ) {gp : GenContFract.Pair ℝ} (hg : g.s.get? n = some gp) :
      gp.a = 1 ∧ ∃ z : ℤ, gp.b = (z : ℝ) := by
    exact GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hg
  induction k using Nat.twoStepInduction with
  | zero =>
      refine ⟨⌊α⌋, 1, ?_, ?_⟩
      · simp [g, GenContFract.zeroth_cont_eq_h_one, GenContFract.of_h_eq_floor]
      · simp [g, GenContFract.zeroth_cont_eq_h_one]
  | one =>
      obtain ⟨gp, hg⟩ := hget 0
      obtain ⟨hga, z, hgb⟩ := hcoeff 0 hg
      refine ⟨z * ⌊α⌋ + 1, z, ?_, ?_⟩
      · rw [GenContFract.first_cont_eq hg, hga, hgb, GenContFract.of_h_eq_floor]
        push_cast
        ring_nf
      · rw [GenContFract.first_cont_eq hg, hgb]
  | more n ih0 ih1 =>
      obtain ⟨gp, hg⟩ := hget (n + 1)
      obtain ⟨hga, z, hgb⟩ := hcoeff (n + 1) hg
      obtain ⟨a₀, b₀, ha₀, hb₀⟩ := ih0
      obtain ⟨a₁, b₁, ha₁, hb₁⟩ := ih1
      have hrec := GenContFract.conts_recurrence (g := g) (n := n) hg rfl rfl
      refine ⟨z * a₁ + a₀, z * b₁ + b₀, ?_, ?_⟩
      · rw [hrec, hgb, hga, ha₁, ha₀]
        push_cast
        ring_nf
      · rw [hrec, hgb, hga, hb₁, hb₀]
        push_cast
        ring_nf

theorem w3_dens_one_le (α : ℝ) (k : ℕ) : 1 ≤ (GenContFract.of α).dens k := by
  induction k with
  | zero => simp
  | succ k ih => exact le_trans ih (GenContFract.of_den_mono (v := α) (n := k))

theorem w3_N_eq_dens {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (N α k : ℝ) = (GenContFract.of α).dens k := by
  by_cases hk : k = 0
  · subst k
    simp [N, Real.convergent_zero]
  · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    obtain ⟨a, b, ha, hb⟩ := w3_conts_int hα k
    obtain ⟨a₀, b₀, ha₀, hb₀⟩ := w3_conts_int hα (k - 1)
    have hdetR := SimpContFract.determinant (s := SimpContFract.of α) (n := k - 1)
      (dz_cf_not_terminated _ hα (k - 1))
    change (GenContFract.of α).nums (k - 1) * (GenContFract.of α).dens ((k - 1) + 1) -
      (GenContFract.of α).dens (k - 1) * (GenContFract.of α).nums ((k - 1) + 1) =
        (-1 : ℝ) ^ ((k - 1) + 1) at hdetR
    rw [Nat.sub_add_cancel hkpos] at hdetR
    rw [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
      GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
      ha₀, hb, hb₀, ha] at hdetR
    have hdet : a₀ * b - b₀ * a = (-1 : ℤ) ^ k := by exact_mod_cast hdetR
    have hflip : a * b₀ - a₀ * b = -((-1 : ℤ) ^ k) := by nlinarith [hdet]
    have hpow : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hcopInt : IsCoprime a b := by
      refine ⟨b₀ * (-((-1 : ℤ) ^ k)), -a₀ * (-((-1 : ℤ) ^ k)), ?_⟩
      calc
        b₀ * (-((-1 : ℤ) ^ k)) * a + -a₀ * (-((-1 : ℤ) ^ k)) * b =
            (a * b₀ - a₀ * b) * (-((-1 : ℤ) ^ k)) := by ring
        _ = 1 := by rw [hflip]; nlinarith [hpow]
    have hcop : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcopInt
    have hbpos : 0 < b := by
      have h := w3_dens_one_le α k
      change 1 ≤ ((GenContFract.of α).conts k).b at h
      rw [hb] at h
      exact_mod_cast h
    have hconv : (α.convergent k : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [w3_convergent_eq_convs, GenContFract.conv_eq_conts_a_div_conts_b, ha, hb]
    have hq : α.convergent k = (a : ℚ) / (b : ℚ) := by exact_mod_cast hconv
    have hden : ((α.convergent k).den : ℤ) = b := by
      rw [hq]
      exact Rat.den_div_eq_of_coprime hbpos hcop
    have hdenR : ((α.convergent k).den : ℝ) = (b : ℝ) := by exact_mod_cast hden
    change ((α.convergent k).den : ℝ) = ((GenContFract.of α).conts k).b
    rw [hb]
    exact hdenR

theorem w3_p_eq_nums {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (p α k : ℝ) = (GenContFract.of α).nums k := by
  have hq : (α.convergent k : ℝ) = (p α k : ℝ) / (N α k : ℝ) := by
    exact_mod_cast (α.convergent k).num_div_den.symm
  rw [w3_N_eq_dens hα k] at hq
  have hc := w3_convergent_eq_convs α k
  rw [GenContFract.conv_eq_num_div_den] at hc
  rw [hq] at hc
  have hd : (GenContFract.of α).dens k ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (w3_dens_one_le α k))
  field_simp [hd] at hc
  linarith

theorem w3_abs_sub_p_div_N_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |α - (p α k : ℝ) / (N α k : ℝ)| ≤
      1 / ((N α k : ℝ) * (N α (k + 1) : ℝ)) := by
  have hq : (α.convergent k : ℝ) = (p α k : ℝ) / (N α k : ℝ) := by
    exact_mod_cast (α.convergent k).num_div_den.symm
  calc
    |α - (p α k : ℝ) / (N α k : ℝ)| = |α - (α.convergent k : ℝ)| := by rw [hq]
    _ ≤ 1 / ((GenContFract.of α).dens k * (GenContFract.of α).dens (k + 1)) :=
      w3_abs_sub_convergent_le hα k
    _ = 1 / ((N α k : ℝ) * (N α (k + 1) : ℝ)) := by
      rw [← w3_N_eq_dens hα k, ← w3_N_eq_dens hα (k + 1)]

theorem w3_N_mono {α : ℝ} (hα : Irrational α) (k : ℕ) :
    N α k ≤ N α (k + 1) := by
  have h : (N α k : ℝ) ≤ (N α (k + 1) : ℝ) := by
    calc
      (N α k : ℝ) = (GenContFract.of α).dens k := w3_N_eq_dens hα k
      _ ≤ (GenContFract.of α).dens (k + 1) := GenContFract.of_den_mono
      _ = (N α (k + 1) : ℝ) := (w3_N_eq_dens hα (k + 1)).symm
  exact_mod_cast h

theorem w3_N_tendsto_atTop {α : ℝ} (hα : Irrational α) :
    Filter.Tendsto (fun k => (N α k : ℝ)) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun k : ℕ => k - 1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro n
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
    omega
  have hfib0 : Filter.Tendsto (fun k : ℕ => Nat.fib ((k - 1) + 2))
      Filter.atTop Filter.atTop := Nat.fib_add_two_strictMono.tendsto_atTop.comp hsub
  have hfib : Filter.Tendsto (fun k : ℕ => Nat.fib (k + 1)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro n
    filter_upwards [(Filter.tendsto_atTop.1 hfib0) n,
      Filter.eventually_ge_atTop 1] with k hk hk1
    have hidx : (k - 1) + 2 = k + 1 := by omega
    simpa only [hidx] using hk
  have hfibR : Filter.Tendsto (fun k : ℕ => (Nat.fib (k + 1) : ℝ))
      Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop.comp hfib
  apply Filter.tendsto_atTop.2
  intro C
  filter_upwards [(Filter.tendsto_atTop.1 hfibR) C,
    Filter.eventually_ge_atTop 1] with k hk hk1
  have hbound : (Nat.fib (k + 1) : ℝ) ≤ (GenContFract.of α).dens k :=
    GenContFract.succ_nth_fib_le_of_nth_den (n := k) (Or.inr
      (dz_cf_not_terminated _ hα (k - 1)))
  rw [w3_N_eq_dens hα k]
  exact hk.trans hbound

theorem w3_determinant {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    p α k * (N α (k - 1) : ℤ) - p α (k - 1) * (N α k : ℤ) =
      (-1 : ℤ) ^ (k - 1) := by
  have hdet := SimpContFract.determinant (s := SimpContFract.of α) (n := k - 1)
    (dz_cf_not_terminated _ hα (k - 1))
  change (GenContFract.of α).nums (k - 1) *
      (GenContFract.of α).dens ((k - 1) + 1) -
    (GenContFract.of α).dens (k - 1) *
      (GenContFract.of α).nums ((k - 1) + 1) =
    (-1 : ℝ) ^ ((k - 1) + 1) at hdet
  rw [Nat.sub_add_cancel hk] at hdet
  have hsign : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k - 1) := by
    have hs : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      calc
        (-1 : ℝ) ^ k = (-1 : ℝ) ^ ((k - 1) + 1) :=
          congrArg (fun n : ℕ => (-1 : ℝ) ^ n) (by omega)
        _ = (-1 : ℝ) ^ (k - 1) * (-1) := by rw [pow_succ]
        _ = -((-1 : ℝ) ^ (k - 1)) := by ring
    calc
      -((-1 : ℝ) ^ k) = -(-((-1 : ℝ) ^ (k - 1))) := congrArg Neg.neg hs
      _ = (-1 : ℝ) ^ (k - 1) := by ring
  have hdet' : (p α k : ℝ) * (N α (k - 1) : ℝ) -
      (p α (k - 1) : ℝ) * (N α k : ℝ) = (-1 : ℝ) ^ (k - 1) := by
    calc
      _ = (GenContFract.of α).nums k * (GenContFract.of α).dens (k - 1) -
          (GenContFract.of α).nums (k - 1) * (GenContFract.of α).dens k := by
            rw [w3_p_eq_nums hα k, w3_N_eq_dens hα (k - 1),
              w3_p_eq_nums hα (k - 1), w3_N_eq_dens hα k]
      _ = -((GenContFract.of α).nums (k - 1) * (GenContFract.of α).dens k -
          (GenContFract.of α).dens (k - 1) * (GenContFract.of α).nums k) := by ring
      _ = -((-1 : ℝ) ^ k) := by rw [hdet]
      _ = (-1 : ℝ) ^ (k - 1) := hsign
  exact_mod_cast hdet'

theorem w3_coprime_p_N {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    (p α k).natAbs.Coprime (N α k) := by
  have hdet := w3_determinant hα hk
  have hpow : ((-1 : ℤ) ^ (k - 1)) * ((-1 : ℤ) ^ (k - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcop : IsCoprime (p α k) (N α k : ℤ) := by
    refine ⟨(N α (k - 1) : ℤ) * ((-1 : ℤ) ^ (k - 1)),
      -(p α (k - 1)) * ((-1 : ℤ) ^ (k - 1)), ?_⟩
    calc
      (N α (k - 1) : ℤ) * ((-1 : ℤ) ^ (k - 1)) * p α k +
          -(p α (k - 1)) * ((-1 : ℤ) ^ (k - 1)) * (N α k : ℤ) =
          (p α k * (N α (k - 1) : ℤ) - p α (k - 1) * (N α k : ℤ)) *
            ((-1 : ℤ) ^ (k - 1)) := by ring
      _ = 1 := by rw [hdet]; exact hpow
  exact Int.isCoprime_iff_nat_coprime.mp hcop

/-- The ratio of consecutive continued-fraction denominators. -/
noncomputable def w3_denRatio (α : ℝ) (k : ℕ) : ℝ :=
  (N α k : ℝ) / (N α (k + 1) : ℝ)

theorem w3_denRatio_pos {α : ℝ} (hα : Irrational α) (k : ℕ) :
    0 < w3_denRatio α k := by
  exact div_pos (by exact_mod_cast w3_N_pos α k)
    (by exact_mod_cast w3_N_pos α (k + 1))

theorem w3_denRatio_le_one {α : ℝ} (hα : Irrational α) (k : ℕ) :
    w3_denRatio α k ≤ 1 := by
  apply (div_le_one (by exact_mod_cast w3_N_pos α (k + 1))).2
  exact_mod_cast w3_N_mono hα k

theorem exists_infinite_E (α : ℝ) (hα : Irrational α) :
    ∃ (E : Set ℕ) (D : ℝ), E.Infinite ∧
      ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
        (N α k : ℝ) / N α (k + 1) ≤ D * ((N α j : ℝ) / N α (j + 1)) := by
  classical
  let R := w3_denRatio α
  let Bounded := ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c ≤ R k
  by_cases hbounded : Bounded
  · obtain ⟨c, hc, hlow⟩ := hbounded
    refine ⟨Set.Ici 1, c⁻¹, ?_, ?_⟩
    · have hcomp : (Set.Ici 1 : Set ℕ)ᶜ.Finite := by
        apply (Set.finite_singleton 0).subset
        intro k hk
        have hk0 : k = 0 := by
          have hn : ¬ 1 ≤ k := by simpa using hk
          omega
        simpa [hk0]
      exact Set.infinite_of_finite_compl hcomp
    · intro k hk j hj
      have hkr : R k ≤ 1 := w3_denRatio_le_one hα k
      have hjlow : c ≤ R j := hlow j (Finset.mem_Icc.mp hj).1
      have hjmul : 1 ≤ c⁻¹ * R j := by
        have hdiv : 1 ≤ R j / c := (le_div_iff₀ hc).2 (by simpa using hjlow)
        simpa [div_eq_mul_inv, mul_comm] using hdiv
      calc
        R k ≤ 1 := hkr
        _ ≤ c⁻¹ * R j := hjmul
  · let E : Set ℕ := {k | 1 ≤ k ∧ ∀ j ∈ Finset.Icc 1 k, R k ≤ R j}
    have hE1 : 1 ∈ E := by
      change 1 ≤ 1 ∧ ∀ j ∈ Finset.Icc 1 1, R 1 ≤ R j
      constructor
      · norm_num
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hEq : j = 1 := by omega
        subst j
        rfl
    have hEinfinite : E.Infinite := by
      by_contra hnot
      have hfin : E.Finite := Classical.not_not.mp hnot
      obtain ⟨j, hjE, hjmin⟩ := Set.exists_min_image E R hfin ⟨1, hE1⟩
      have hjpos : 0 < R j := w3_denRatio_pos hα j
      have hlower : ∀ k : ℕ, 1 ≤ k → R j ≤ R k := by
        intro k hk
        obtain ⟨i, hi, hmin⟩ := Set.exists_min_image (Set.Icc 1 k) R
          (Set.finite_Icc 1 k) ⟨k, hk, le_rfl⟩
        have hiE : i ∈ E := by
          refine ⟨hi.1, ?_⟩
          intro l hl
          have hli := Finset.mem_Icc.mp hl
          exact hmin l ⟨by omega, le_trans hli.2 hi.2⟩
        exact le_trans (hjmin i hiE) (hmin k ⟨hk, le_rfl⟩)
      exact hbounded ⟨R j, hjpos, hlower⟩
    refine ⟨E, 1, hEinfinite, ?_⟩
    intro k hk j hj
    simpa [R, w3_denRatio] using hk.2 j hj

end HRTSym

end
