module

public import Mathlib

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

theorem w3_not_terminated_of_irrational {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ¬ (GenContFract.of α).TerminatedAt k := by
  intro hk
  have hterm : (GenContFract.of α).Terminates := ⟨k, hk⟩
  obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat α).mp hterm
  exact hα ⟨q, hq.symm⟩

theorem w3_abs_sub_convergent_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |α - (α.convergent k : ℝ)| ≤
      1 / ((GenContFract.of α).dens k * (GenContFract.of α).dens (k + 1)) := by
  rw [w3_convergent_eq_convs α k]
  exact GenContFract.abs_sub_convs_le (w3_not_terminated_of_irrational hα k)

theorem w3_dens_monotone (α : ℝ) (k : ℕ) :
    (GenContFract.of α).dens k ≤ (GenContFract.of α).dens (k + 1) :=
  GenContFract.of_den_mono

theorem w3_convergent_add_int (α : ℝ) (m : ℤ) (k : ℕ) :
    (α + (m : ℝ)).convergent k = (m : ℚ) + α.convergent k := by
  induction k generalizing α m with
  | zero => simp [Real.convergent_zero, Int.floor_add_intCast, add_comm]
  | succ k ih =>
      rw [Real.convergent_succ, Real.convergent_succ, Int.fract_add_intCast,
        Int.floor_add_intCast]
      push_cast
      ring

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

theorem w3_shift_invariant (α : ℝ) (m : ℤ) (k : ℕ) :
    N (α + (m : ℝ)) k = N α k := by
  simp only [N, w3_convergent_add_int]
  exact w3_den_add_int _ _

theorem w3_fract_den_invariant (α : ℝ) (k : ℕ) :
    N (Int.fract α) k = N α k := by
  simp only [N, w3_convergent_fract]
  exact w3_den_sub_int _ _

theorem w3_convergent_den_add_int (α : ℝ) (m : ℤ) (k : ℕ) :
    ((α + (m : ℝ)).convergent k).den = (α.convergent k).den :=
  w3_shift_invariant α m k

theorem w3_convergent_den_fract (α : ℝ) (k : ℕ) :
    ((Int.fract α).convergent k).den = (α.convergent k).den :=
  w3_fract_den_invariant α k

/-- The partial denominator attached to the `i`th noninitial continued-fraction step.
For indices `i ≥ 2`, this is the usual partial quotient `a_i`. -/
noncomputable def w3_partialQuotient (α : ℝ) (i : ℕ) : ℝ :=
  (((GenContFract.of α).partDens.get? (i - 1)).getD 1)

theorem w3_dens_recurrence {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (GenContFract.of α).dens (k + 2) =
      w3_partialQuotient α (k + 2) * (GenContFract.of α).dens (k + 1) +
        (GenContFract.of α).dens k ∧
    1 ≤ w3_partialQuotient α (k + 2) := by
  let g := GenContFract.of α
  have hnot : ¬ g.TerminatedAt (k + 1) := by
    intro ht
    have ht' : (GenContFract.of α).TerminatedAt (k + 1) := ht
    have ht'' : (GenContFract.of α).Terminates := ⟨k + 1, ht'⟩
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat α).mp ht''
    exact hα ⟨q, hq.symm⟩
  have hsne : g.s.get? (k + 1) ≠ none := by
    intro hnone
    apply hnot
    exact (GenContFract.terminatedAt_iff_s_none).2 hnone
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hsne
  have hb1 : 1 ≤ gp.b := by
    have hp : g.partDens.get? (k + 1) = some gp.b :=
      GenContFract.partDen_eq_s_b hgp
    exact GenContFract.of_one_le_get?_partDen hp
  have ha : gp.a = 1 := by
    have hp : g.partNums.get? (k + 1) = some gp.a :=
      GenContFract.partNum_eq_s_a hgp
    exact GenContFract.of_partNum_eq_one hp
  have hrec := GenContFract.dens_recurrence (g := g) (n := k) hgp rfl rfl
  have hpart : g.partDens.get? (k + 1) = some gp.b :=
    GenContFract.partDen_eq_s_b hgp
  constructor
  · change (GenContFract.of α).dens (k + 2) =
        (((GenContFract.of α).partDens.get? (k + 2 - 1)).getD 1) *
          (GenContFract.of α).dens (k + 1) + (GenContFract.of α).dens k
    rw [show k + 2 - 1 = k + 1 by omega, hpart]
    simpa [g, ha] using hrec
  · change 1 ≤ ((GenContFract.of α).partDens.get? (k + 2 - 1)).getD 1
    rw [show k + 2 - 1 = k + 1 by omega, hpart]
    exact hb1

theorem w3_dens_mono (α : ℝ) (k : ℕ) :
    (GenContFract.of α).dens k ≤ (GenContFract.of α).dens (k + 1) :=
  GenContFract.of_den_mono

theorem w3_dens_strict_mono_from_one {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of α).dens k < (GenContFract.of α).dens (k + 1) := by
  obtain ⟨hrec, ha⟩ := w3_dens_recurrence hα (k - 1)
  have hidx : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hidx2 : k - 1 + 2 = k + 1 := by omega
  rw [hidx2] at ha
  rw [hidx, hidx2] at hrec
  have hpos : 0 < (GenContFract.of α).dens (k - 1) := by
    have hd : 1 ≤ (GenContFract.of α).dens (k - 1) := by
      induction k - 1 with
      | zero => simp
      | succ n ih =>
          exact le_trans ih (GenContFract.of_den_mono (v := α) (n := n))
    linarith
  rw [hrec]
  have hm : 0 ≤ (w3_partialQuotient α (k + 1) - 1) *
      (GenContFract.of α).dens k :=
    mul_nonneg (sub_nonneg.mpr ha)
      (le_trans hpos.le (by simpa [hidx] using w3_dens_mono α (k - 1)))
  have hy : 0 < (GenContFract.of α).dens (k - 1) := hpos
  nlinarith

theorem w3_conts_int {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ a b : ℤ, ((GenContFract.of α).conts k).a = (a : ℝ) ∧
      ((GenContFract.of α).conts k).b = (b : ℝ) := by
  let g := GenContFract.of α
  have hget (n : ℕ) : ∃ gp, g.s.get? n = some gp := by
    have hnot : ¬ g.TerminatedAt n := w3_not_terminated_of_irrational hα n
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
      (w3_not_terminated_of_irrational hα (k - 1))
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

theorem w3_N_recurrence {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (N α (k + 2) : ℝ) = w3_partialQuotient α (k + 2) * (N α (k + 1) : ℝ) +
      (N α k : ℝ) ∧ 1 ≤ w3_partialQuotient α (k + 2) := by
  obtain ⟨hrec, ha⟩ := w3_dens_recurrence hα k
  rw [w3_N_eq_dens hα (k + 2), w3_N_eq_dens hα (k + 1), w3_N_eq_dens hα k]
  exact ⟨hrec, ha⟩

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

theorem w3_N_strict_mono_from_one {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    N α k < N α (k + 1) := by
  have h : (N α k : ℝ) < (N α (k + 1) : ℝ) := by
    rw [w3_N_eq_dens hα k, w3_N_eq_dens hα (k + 1)]
    exact w3_dens_strict_mono_from_one hα hk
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
      (w3_not_terminated_of_irrational hα (k - 1)))
  rw [w3_N_eq_dens hα k]
  exact hk.trans hbound

theorem w3_determinant {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    p α k * (N α (k - 1) : ℤ) - p α (k - 1) * (N α k : ℤ) =
      (-1 : ℤ) ^ (k - 1) := by
  have hdet := SimpContFract.determinant (s := SimpContFract.of α) (n := k - 1)
    (w3_not_terminated_of_irrational hα (k - 1))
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

theorem w3_convergent_pos_of_one_lt (x : ℝ) (hx : 1 < x) (hxi : Irrational x) (n : ℕ) :
    0 < x.convergent n := by
  induction n generalizing x hx hxi with
  | zero =>
      rw [Real.convergent_zero]
      exact_mod_cast (Int.floor_pos.mpr hx.le)
  | succ n ih =>
      have hfr : 0 < Int.fract x := Int.fract_pos.mpr (by
        intro hfloor
        exact hxi ⟨Int.floor x, hfloor.symm⟩)
      have htail : 1 < (Int.fract x)⁻¹ :=
        (one_lt_inv₀ hfr).2 (Int.fract_lt_one x)
      have htailirr : Irrational (Int.fract x)⁻¹ := by
        apply Irrational.inv
        rw [Int.fract, sub_eq_add_neg]
        exact hxi.sub_intCast (Int.floor x)
      rw [Real.convergent_succ]
      have hfloor : 0 < (⌊x⌋ : ℚ) := by
        exact_mod_cast (Int.floor_pos.mpr hx.le)
      exact add_pos hfloor (inv_pos.mpr (ih _ htail htailirr))

theorem w3_convergent_succ_of_unit_interval {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (n : ℕ) : x.convergent (n + 1) = ((x⁻¹).convergent n)⁻¹ := by
  rw [Real.convergent_succ]
  have hfloor : (⌊x⌋ : ℤ) = 0 := Int.floor_eq_zero_iff.mpr ⟨hx0.le, hx1⟩
  have hfract : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  simp [hfloor, hfract]

theorem w3_den_one_sub (q : ℚ) : (1 - q).den = q.den := by
  simpa [sub_eq_add_neg, Rat.neg_den] using w3_den_add_int (-q) 1

theorem w3_reflection_convergent_large {θ : ℝ} (hθirr : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₁ : 2 ≤ Int.floor (θ⁻¹)) (n : ℕ) :
    (1 - θ).convergent (n + 1) = 1 - θ.convergent n := by
  let x := θ⁻¹
  let y := x - 1
  let z := y⁻¹
  have hxirr : Irrational x := by simpa [x] using hθirr.inv
  have hxgt1 : 1 < x := by
    dsimp [x]
    exact (one_lt_inv₀ hθ0).2 hθ1
  have hxge2 : 2 ≤ x := by
    have hfloor : (2 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast ha₁
    exact le_trans hfloor (Int.floor_le x)
  have hxgt2 : 2 < x := by
    have hne : x ≠ 2 := by
      intro h
      exact hxirr ⟨2, h.symm⟩
    exact lt_of_le_of_ne hxge2 (Ne.symm hne)
  have hygt1 : 1 < y := by dsimp [y]; linarith
  have hyirr : Irrational y := by
    dsimp [y]
    simpa using hxirr.sub_intCast 1
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hzlt1 : z < 1 := by
    dsimp [z]
    exact inv_lt_one_of_one_lt₀ hygt1
  have hβ0 : 0 < 1 - θ := by linarith
  have hβ1 : 1 - θ < 1 := by linarith
  have hβfloor : Int.floor (1 - θ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hβ0.le, hβ1⟩
  have hβfract : Int.fract (1 - θ) = 1 - θ :=
    Int.fract_eq_self.mpr ⟨hβ0.le, hβ1⟩
  have hθfloor : Int.floor θ = 0 := Int.floor_eq_zero_iff.mpr ⟨hθ0.le, hθ1⟩
  have hθfract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩
  have hxpos : 0 < x := by linarith
  have hxinvlt : x⁻¹ < 1 := (inv_lt_one₀ hxpos).2 hxgt1
  have hβinv : (1 - θ)⁻¹ = 1 + z := by
    have hθeq : θ = x⁻¹ := by simp [x, hθ0.ne']
    have hβden : 1 - x⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr hxinvlt)
    have hyne : x - 1 ≠ 0 := ne_of_gt (by linarith : 0 < x - 1)
    rw [hθeq]
    dsimp [z, y]
    field_simp [hxpos.ne', hβden, hyne]
    ring
  have hβinvfloor : Int.floor ((1 - θ)⁻¹) = 1 := by
    rw [hβinv]
    apply Int.floor_eq_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Int.cast_one] using le_add_of_nonneg_right hzpos.le
    · simpa only [Int.cast_one, add_comm] using add_lt_add_left hzlt1 (1 : ℝ)
  have hshiftZ (m : ℕ) : (1 + z).convergent m = 1 + z.convergent m := by
    have hz := w3_convergent_add_int z 1 m
    simpa [add_comm] using hz
  have hyshift (m : ℕ) : y.convergent m = x.convergent m - 1 := by
    have hy := w3_convergent_add_int x (-1) m
    simpa [y, sub_eq_add_neg, add_comm] using hy
  cases n with
  | zero =>
      rw [Real.convergent_succ, hβfloor, hβfract]
      simp [Real.convergent_zero, hβinvfloor, hθfloor]
  | succ n =>
      have hrpos : 0 < y.convergent n := w3_convergent_pos_of_one_lt y hygt1 hyirr n
      have hxrel : x.convergent n = y.convergent n + 1 := by
        have h := hyshift n
        linarith
      have hid : (1 + (y.convergent n)⁻¹)⁻¹ = 1 - (y.convergent n + 1)⁻¹ := by
        field_simp [ne_of_gt hrpos, ne_of_gt (by linarith : 0 < y.convergent n + 1)]
        ring
      calc
        (1 - θ).convergent (n + 1 + 1) = ((1 - θ)⁻¹.convergent (n + 1))⁻¹ := by
          rw [Real.convergent_succ, hβfloor, hβfract]
          simp
        _ = (1 + z.convergent (n + 1))⁻¹ := by rw [hβinv, hshiftZ]
        _ = (1 + (y.convergent n)⁻¹)⁻¹ := by
          rw [w3_convergent_succ_of_unit_interval hzpos hzlt1 n]
          simpa [z]
        _ = 1 - (y.convergent n + 1)⁻¹ := hid
        _ = 1 - θ.convergent (n + 1) := by
          rw [← hxrel, Real.convergent_succ, hθfloor, hθfract]
          simp [x]

theorem w3_reflection_den_large {θ : ℝ} (hθirr : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₁ : 2 ≤ Int.floor (θ⁻¹)) (k : ℕ) :
    N (1 - θ) (k + 1) = N θ k := by
  unfold N
  rw [w3_reflection_convergent_large hθirr hθ0 hθ1 ha₁ k]
  exact w3_den_one_sub _

theorem w3_reflection_convergent_one {θ : ℝ} (hθirr : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₁ : Int.floor (θ⁻¹) = 1) (n : ℕ) :
    (1 - θ).convergent (n + 1) = 1 - θ.convergent (n + 2) := by
  let x := θ⁻¹
  let z := (Int.fract x)⁻¹
  have hxirr : Irrational x := by simpa [x] using hθirr.inv
  have hxgt1 : 1 < x := by
    dsimp [x]
    exact (one_lt_inv₀ hθ0).2 hθ1
  have hxfloor : Int.floor x = 1 := by simpa [x] using ha₁
  have hxfractpos : 0 < Int.fract x := Int.fract_pos.mpr (by
    intro hfloor
    exact hxirr ⟨Int.floor x, hfloor.symm⟩)
  have hxfractlt : Int.fract x < 1 := Int.fract_lt_one x
  have hzgt1 : 1 < z := by
    dsimp [z]
    exact (one_lt_inv₀ hxfractpos).2 hxfractlt
  have hzirr : Irrational z := by
    dsimp [z]
    exact (hxirr.sub_intCast (Int.floor x)).inv
  have hxfloor_cast : (Int.floor x : ℝ) = 1 := by exact_mod_cast hxfloor
  have hxfract : Int.fract x = x - 1 := by
    rw [Int.fract, hxfloor_cast]
  have hβ0 : 0 < 1 - θ := by linarith
  have hβ1 : 1 - θ < 1 := by linarith
  have hβfloor : Int.floor (1 - θ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hβ0.le, hβ1⟩
  have hβfract : Int.fract (1 - θ) = 1 - θ :=
    Int.fract_eq_self.mpr ⟨hβ0.le, hβ1⟩
  have hθfloor : Int.floor θ = 0 := Int.floor_eq_zero_iff.mpr ⟨hθ0.le, hθ1⟩
  have hθfract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩
  have hθeq : θ = x⁻¹ := by simp [x, hθ0.ne']
  have hβinv : (1 - θ)⁻¹ = 1 + z := by
    have hxpos : 0 < x := by linarith
    have hxinvlt : x⁻¹ < 1 := (inv_lt_one₀ hxpos).2 hxgt1
    have hβden : 1 - x⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr hxinvlt)
    have hxsub : x - 1 ≠ 0 := ne_of_gt (by linarith [hxgt1])
    rw [hθeq]
    dsimp [z]
    field_simp [hxgt1.ne', hβden, hxsub]
    rw [hxfract]
    ring
  have hshiftZ (m : ℕ) : (1 + z).convergent m = 1 + z.convergent m := by
    have hz := w3_convergent_add_int z 1 m
    simpa [add_comm] using hz
  have hxrec : x.convergent (n + 1) = 1 + (z.convergent n)⁻¹ := by
    rw [Real.convergent_succ, hxfloor]
    rfl
  have hθtwo : θ.convergent (n + 2) = (x.convergent (n + 1))⁻¹ := by
    rw [Real.convergent_succ, hθfloor, hθfract]
    simp [x]
  have hrpos : 0 < z.convergent n := w3_convergent_pos_of_one_lt z hzgt1 hzirr n
  have hid : (1 + z.convergent n)⁻¹ =
      1 - (1 + (z.convergent n)⁻¹)⁻¹ := by
    have hr1 : 0 < 1 + z.convergent n := by linarith
    have hri1 : 0 < 1 + (z.convergent n)⁻¹ := by positivity
    field_simp [ne_of_gt hr1, ne_of_gt hri1, ne_of_gt hrpos]
    ring
  calc
    (1 - θ).convergent (n + 1) = ((1 - θ)⁻¹.convergent n)⁻¹ := by
      rw [Real.convergent_succ, hβfloor, hβfract]
      simp
    _ = (1 + z.convergent n)⁻¹ := by rw [hβinv, hshiftZ]
    _ = 1 - (1 + (z.convergent n)⁻¹)⁻¹ := hid
    _ = 1 - θ.convergent (n + 2) := by rw [hθtwo, hxrec]

theorem w3_reflection_den_one {θ : ℝ} (hθirr : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₁ : Int.floor (θ⁻¹) = 1)
    {k : ℕ} (hk : 2 ≤ k) : N (1 - θ) (k - 1) = N θ k := by
  have hn1 : k - 1 = (k - 2) + 1 := by omega
  have hn2 : k = (k - 2) + 2 := by omega
  have hconv : (1 - θ).convergent (k - 1) = 1 - θ.convergent k := by
    rw [hn1, hn2]
    exact w3_reflection_convergent_one hθirr hθ0 hθ1 ha₁ (k - 2)
  unfold N
  rw [hconv]
  exact w3_den_one_sub _

theorem w3_reflection_denominator_cases {θ : ℝ} (hθirr : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (Int.floor (θ⁻¹) = 1 ∧ ∀ k : ℕ, 2 ≤ k →
      N (1 - θ) (k - 1) = N θ k) ∨
    (2 ≤ Int.floor (θ⁻¹) ∧ ∀ k : ℕ,
      N (1 - θ) (k + 1) = N θ k) := by
  have hxirr : Irrational (θ⁻¹) := hθirr.inv
  have hxgt1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).2 hθ1
  have hfloorpos : 0 < Int.floor (θ⁻¹) := Int.floor_pos.mpr hxgt1.le
  have hnat : 1 ≤ Int.floor (θ⁻¹) := hfloorpos
  rcases eq_or_lt_of_le hnat with h | h
  · exact Or.inl ⟨by omega, fun k hk => w3_reflection_den_one hθirr hθ0 hθ1 (by omega) hk⟩
  · have htwo : 2 ≤ Int.floor (θ⁻¹) := by omega
    exact Or.inr ⟨htwo, fun k => w3_reflection_den_large hθirr hθ0 hθ1 htwo k⟩

end HRTSym

end
