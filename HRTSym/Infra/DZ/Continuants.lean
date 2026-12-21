module

public import Mathlib

public section
noncomputable section
namespace HRTSym
open GenContFract

/-- Integer continuants, including the two auxiliary initial values. -/
lemma dz_contsAux_integral (v : ℝ) (n : ℕ) :
    ∃ c : GenContFract.Pair ℤ,
      (GenContFract.of v).contsAux n = c.map (fun z : ℤ => (z : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let g := GenContFract.of v
    rcases n with (_ | _ | n)
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊v⌋, 1⟩, by simp [contsAux, of_h_eq_floor, Pair.map]⟩
    · obtain ⟨p, hp⟩ := ih (n + 1) (by omega)
      rcases hs : g.s.get? n with _ | gp
      · refine ⟨p, ?_⟩
        have hh : g.contsAux (n + 2) = g.contsAux (n + 1) :=
          contsAux_stable_of_terminated (n + 1).le_succ hs
        exact hh.trans hp
      · obtain ⟨pp, hpp⟩ := ih n (by omega)
        obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z * p.a + pp.a, z * p.b + pp.b⟩, ?_⟩
        rw [contsAux_recurrence hs hpp hp]
        cases p
        cases pp
        simp [ha, hz, Pair.map]

lemma dz_conts_integral (v : ℝ) (n : ℕ) :
    ∃ A B : ℤ, (GenContFract.of v).nums n = (A : ℝ) ∧
      (GenContFract.of v).dens n = (B : ℝ) := by
  obtain ⟨⟨A, B⟩, hc⟩ := dz_contsAux_integral v (n + 1)
  refine ⟨A, B, ?_, ?_⟩ <;>
    simp [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hc, Pair.map]

lemma dz_cf_not_terminated (α : ℝ) (hα : Irrational α) (n : ℕ) :
    ¬(GenContFract.of α).TerminatedAt n := by
  intro ht
  obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_of_terminates ⟨n, ht⟩
  exact hα.ne_rat q hq

/-- The real continuants of Mathlib's continued fraction are exactly the
reduced numerator and denominator used in the frozen statement. -/
theorem dz_continuants_eq_rat (α : ℝ) (hα : Irrational α) (n : ℕ) :
    (GenContFract.of α).nums n = ((α.convergent n).num : ℝ) ∧
      (GenContFract.of α).dens n = ((α.convergent n).den : ℝ) := by
  let g := GenContFract.of α
  obtain ⟨A, B, hA, hB⟩ := dz_conts_integral α n
  obtain ⟨C, F, hC, hF⟩ := dz_conts_integral α (n + 1)
  have hd := (SimpContFract.of α).determinant (dz_cf_not_terminated α hα n)
  change g.nums n * g.dens (n + 1) - g.dens n * g.nums (n + 1) = _ at hd
  rw [hA, hB, hC, hF] at hd
  have hdZ : A * F - B * C = (-1 : ℤ) ^ (n + 1) := by exact_mod_cast hd
  have hs : ((-1 : ℤ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hcop : IsCoprime A B := by
    refine ⟨F * (-1) ^ (n + 1), -C * (-1) ^ (n + 1), ?_⟩
    calc
      _ = (A * F - B * C) * (-1) ^ (n + 1) := by ring
      _ = 1 := by rw [hdZ, ← sq, hs]
  have hcop' := Int.isCoprime_iff_nat_coprime.mp hcop
  have hposR : (0 : ℝ) < g.dens n := by
    have hl := GenContFract.succ_nth_fib_le_of_nth_den
      (v := α) (n := n) (Or.inr (dz_cf_not_terminated α hα (n - 1)))
    have hf : (0 : ℝ) < Nat.fib (n + 1) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    exact hf.trans_le hl
  have hpos : 0 < B := by rw [hB] at hposR; exact_mod_cast hposR
  have hqR : (α.convergent n : ℝ) = (A : ℝ) / (B : ℝ) := by
    rw [← Real.convs_eq_convergent, conv_eq_num_div_den, hA, hB]
  have hq : α.convergent n = (A / B : ℚ) := by exact_mod_cast hqR
  constructor
  · rw [hA, hq, Rat.num_div_eq_of_coprime hpos hcop']
  · have hden := Rat.den_div_eq_of_coprime hpos hcop'
    have hdenR := congrArg (fun z : ℤ => (z : ℝ)) hden
    simpa only [hq, Int.cast_natCast, hB] using hdenR.symm

theorem dz_convergent_approx (α : ℝ) (hα : Irrational α) (n : ℕ) :
    |α - (α.convergent n : ℝ)| ≤
      1 / (((α.convergent n).den : ℝ) * (α.convergent (n + 1)).den) := by
  have hh := GenContFract.abs_sub_convs_le (dz_cf_not_terminated α hα n)
  rw [Real.convs_eq_convergent, (dz_continuants_eq_rat α hα n).2,
    (dz_continuants_eq_rat α hα (n + 1)).2] at hh
  exact hh

lemma dz_convergent_den_mono (α : ℝ) (hα : Irrational α) (n : ℕ) :
    (α.convergent n).den ≤ (α.convergent (n + 1)).den := by
  have hh := GenContFract.of_den_mono (v := α) (n := n)
  rw [(dz_continuants_eq_rat α hα n).2,
    (dz_continuants_eq_rat α hα (n + 1)).2] at hh
  exact_mod_cast hh

theorem dz_convergent_determinant (α : ℝ) (hα : Irrational α) (n : ℕ) :
    (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) -
      ((α.convergent n).den : ℤ) * (α.convergent (n + 1)).num =
        (-1 : ℤ) ^ (n + 1) := by
  have hh := (SimpContFract.of α).determinant (dz_cf_not_terminated α hα n)
  change (GenContFract.of α).nums n * (GenContFract.of α).dens (n + 1) -
    (GenContFract.of α).dens n * (GenContFract.of α).nums (n + 1) = _ at hh
  rw [(dz_continuants_eq_rat α hα n).1, (dz_continuants_eq_rat α hα n).2,
    (dz_continuants_eq_rat α hα (n + 1)).1,
    (dz_continuants_eq_rat α hα (n + 1)).2] at hh
  exact_mod_cast hh

/-- The numerator and denominator recurrences share a positive integral
partial quotient. -/
theorem dz_convergent_recurrence (α : ℝ) (hα : Irrational α) (n : ℕ) :
    ∃ a : ℤ, 1 ≤ a ∧
      (α.convergent (n + 2)).num = a * (α.convergent (n + 1)).num +
        (α.convergent n).num ∧
      ((α.convergent (n + 2)).den : ℤ) = a * (α.convergent (n + 1)).den +
        (α.convergent n).den := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp
    (dz_cf_not_terminated α hα (n + 1))
  obtain ⟨ha, a, hb⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hgp
  have hpos := GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hgp)
  rw [hb] at hpos
  refine ⟨a, by exact_mod_cast hpos, ?_, ?_⟩
  · have hh := GenContFract.nums_recurrence hgp rfl rfl
    rw [ha, hb, one_mul, (dz_continuants_eq_rat α hα n).1,
      (dz_continuants_eq_rat α hα (n + 1)).1,
      (dz_continuants_eq_rat α hα (n + 2)).1] at hh
    exact_mod_cast hh
  · have hh := GenContFract.dens_recurrence hgp rfl rfl
    rw [ha, hb, one_mul, (dz_continuants_eq_rat α hα n).2,
      (dz_continuants_eq_rat α hα (n + 1)).2,
      (dz_continuants_eq_rat α hα (n + 2)).2] at hh
    exact_mod_cast hh

lemma dz_den_two_step (α : ℝ) (hα : Irrational α) (n : ℕ) :
    2 * (α.convergent n).den ≤ (α.convergent (n + 2)).den := by
  obtain ⟨a, ha, _, hd⟩ := dz_convergent_recurrence α hα n
  have hm : ((α.convergent n).den : ℤ) ≤ (α.convergent (n + 1)).den := by
    exact_mod_cast dz_convergent_den_mono α hα n
  have hp : (0 : ℤ) ≤ (α.convergent (n + 1)).den := by positivity
  have hh := mul_le_mul_of_nonneg_right ha hp
  have he : 2 * ((α.convergent n).den : ℤ) ≤ (α.convergent (n + 2)).den := by omega
  exact_mod_cast he

end HRTSym
end
end
