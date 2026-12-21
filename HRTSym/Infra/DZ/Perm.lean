module

public import Mathlib
public import HRTSym.Frozen.Defs.DistInt

public section
noncomputable section
namespace HRTSym

/-- The index `n ∈ [1,N]` with `n ≡ q J (mod N)`. -/
def dzNOf (N q : ℕ) (J : ℤ) : ℕ := ((((q : ℤ) * J - 1) % (N : ℤ)) + 1).toNat

/-- The representative of `n p (mod N)` nearest to `N x`. -/
def dzJrep (N p : ℕ) (x : ℝ) (n : ℕ) : ℤ :=
  (n : ℤ) * p + N * round (x - (n : ℝ) * p / N)

lemma dzJrep_eq (N p : ℕ) (x : ℝ) (n : ℕ) :
    dzJrep N p x n = (n : ℤ) * p + N * round (x - (n : ℝ) * p / N) := by
  unfold dzJrep; rfl

lemma dzNOf_mem (N q : ℕ) (hN : 0 < N) (J : ℤ) :
    dzNOf N q J ∈ Finset.Icc 1 N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg ((q : ℤ) * J - 1) hN'.ne'
  have h2 := Int.emod_lt_of_pos ((q : ℤ) * J - 1) hN'
  unfold dzNOf
  apply Finset.mem_Icc.mpr
  omega

lemma dzNOf_cast (N q : ℕ) (hN : 0 < N) (J : ℤ) :
    (dzNOf N q J : ℤ) = ((q : ℤ) * J - 1) % N + 1 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg ((q : ℤ) * J - 1) hN'.ne'
  unfold dzNOf
  omega

lemma dzNOf_modEq (N q : ℕ) (hN : 0 < N) (J : ℤ) :
    (N : ℤ) ∣ (dzNOf N q J : ℤ) - (q : ℤ) * J := by
  rw [dzNOf_cast N q hN J]
  have := Int.emod_add_mul_ediv ((q : ℤ) * J - 1) N
  exact ⟨-(((q : ℤ) * J - 1) / N), by linarith⟩

lemma dzJrep_dvd (N p : ℕ) (x : ℝ) (n : ℕ) :
    (N : ℤ) ∣ dzJrep N p x n - (n : ℤ) * p := by
  unfold dzJrep; exact ⟨round (x - (n : ℝ) * p / N), by ring⟩

lemma dzJrep_dist (N p : ℕ) (hN : 0 < N) (x : ℝ) (n : ℕ) :
    |(N : ℝ) * x - dzJrep N p x n| = N * distInt (x - (n : ℝ) * p / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold dzJrep distInt
  push_cast
  have : (N : ℝ) * x - ((n : ℝ) * p + N * round (x - (n : ℝ) * p / N)) =
      N * ((x - (n : ℝ) * p / N) - round (x - (n : ℝ) * p / N)) := by
    field_simp
    ring
  rw [this, abs_mul, abs_of_pos hNr]

lemma dz_rep_unique (N : ℕ) (hN : 0 < N) (x : ℝ) (J J' : ℤ)
    (hd : (N : ℤ) ∣ J - J') (h1 : |(N : ℝ) * x - J| < N / 2)
    (h2 : |(N : ℝ) * x - J'| ≤ N / 2) : J = J' := by
  obtain ⟨m, hm⟩ := hd
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (J : ℝ) - J' = N * m := by exact_mod_cast hm
  have hlt : |(N : ℝ) * m| < N := by
    rw [← hm']
    have := abs_sub (-( (N : ℝ) * x - J)) ((-( (N : ℝ) * x - J')))
    have e : (J : ℝ) - J' = (-((N : ℝ) * x - J)) - (-((N : ℝ) * x - J')) := by ring
    rw [e]
    calc _ ≤ |-((N : ℝ) * x - J)| + |-((N : ℝ) * x - J')| := abs_sub _ _
      _ = |(N : ℝ) * x - J| + |(N : ℝ) * x - J'| := by rw [abs_neg, abs_neg]
      _ < N := by linarith
  rw [abs_mul, abs_of_pos hNr] at hlt
  have : |(m : ℝ)| < 1 := by nlinarith [abs_nonneg (m : ℝ)]
  have hm0 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast (by simpa using this : |((m : ℤ) : ℝ)| < 1)
    exact abs_lt.mp this |> fun h => by omega
  subst hm0
  linarith [show (J : ℤ) - J' = 0 by simpa using hm]

section
variable (N p q : ℕ) (hN : 0 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1)

include hN hpq

lemma dzNOf_Jrep (x : ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    dzNOf N q (dzJrep N p x n) = n := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  obtain ⟨s, hs⟩ := hpq
  obtain ⟨r, hr⟩ : ∃ r : ℤ, dzJrep N p x n = (n : ℤ) * p + N * r := ⟨_, rfl⟩
  have hmod : ((q : ℤ) * dzJrep N p x n - 1) % N = (n : ℤ) - 1 := by
    have : (q : ℤ) * dzJrep N p x n - 1 = ((n : ℤ) - 1) + N * (s * n + q * r) := by
      rw [hr]
      have : (q : ℤ) * p = 1 + N * s := by linarith
      linear_combination (n : ℤ) * this
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have := dzNOf_cast N q hN (dzJrep N p x n)
  rw [hmod] at this
  omega

lemma dzJrep_NOf (x : ℝ) (J : ℤ) (hJ : |(N : ℝ) * x - J| < N / 2) :
    dzJrep N p x (dzNOf N q J) = J := by
  have hmem := dzNOf_mem N q hN J
  symm
  apply dz_rep_unique N hN x J _ _ hJ
  · have h := dzJrep_dist N p hN x (dzNOf N q J)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [h]
    have : distInt (x - ((dzNOf N q J : ℕ) : ℝ) * p / N) ≤ 1 / 2 := by
      unfold distInt; exact abs_sub_round _
    nlinarith
  · -- congruence: J ≡ n' p ≡ p q J
    obtain ⟨s, hs⟩ := hpq
    obtain ⟨a, ha⟩ := dzNOf_modEq N q hN J
    obtain ⟨b, hb⟩ := dzJrep_dvd N p x (dzNOf N q J)
    refine ⟨-(b + p * a + s * J), ?_⟩
    have : (q : ℤ) * p = 1 + N * s := by linarith
    have e1 : (dzNOf N q J : ℤ) = q * J + N * a := by linarith
    have e2 : dzJrep N p x (dzNOf N q J) = (dzNOf N q J : ℤ) * p + N * b := by linarith
    rw [e2, e1]
    linear_combination (-(J : ℤ)) * this

lemma dzJrep_inj (x : ℝ) (n n' : ℕ) (hn : n ∈ Finset.Icc 1 N) (hn' : n' ∈ Finset.Icc 1 N)
    (h : dzJrep N p x n = dzJrep N p x n') : n = n' := by
  have := dzNOf_Jrep N p q hN hpq x n hn
  rw [h, dzNOf_Jrep N p q hN hpq x n' hn'] at this
  exact this.symm

end

/-- The weights `n/N` as fractional parts. -/
lemma dz_weight (N q : ℕ) (hN : 0 < N) (J : ℤ) :
    ((dzNOf N q J : ℕ) : ℝ) / N =
      Int.fract ((q : ℝ) * J / N) + if (N : ℤ) ∣ (q : ℤ) * J then 1 else 0 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℤ := (q : ℤ) * J with ha
  have hcast : (q : ℝ) * J / N = (a : ℝ) / N := by simp [ha]
  rw [hcast]
  have hr0 := Int.emod_nonneg a hN'.ne'
  have hr1 := Int.emod_lt_of_pos a hN'
  have hdec := Int.emod_add_mul_ediv a N
  have hnof := dzNOf_cast N q hN J
  have hfr : Int.fract ((a : ℝ) / N) = ((a % N : ℤ) : ℝ) / N := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, a / N, ?_⟩
    · rw [div_lt_one hNr]; exact_mod_cast hr1
    · have : (a : ℝ) = ((a % N : ℤ) : ℝ) + N * ((a / N : ℤ) : ℝ) := by exact_mod_cast hdec.symm
      field_simp
      linarith
  rw [hfr]
  by_cases hd : (N : ℤ) ∣ a
  · rw [if_pos hd]
    have h0 : a % N = 0 := Int.emod_eq_zero_of_dvd hd
    have : (dzNOf N q J : ℤ) = N := by
      have : (a - 1) % N = N - 1 := by
        have : a - 1 = (N - 1) + N * (a / N - 1) := by
          have := Int.emod_add_mul_ediv a N; rw [h0] at this; linarith
        rw [this, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hnof]; simp only [ha] at this ⊢; omega
    have h2 : ((dzNOf N q J : ℕ) : ℝ) = N := by exact_mod_cast this
    rw [h2, h0]; simp [hNr.ne']
  · rw [if_neg hd]
    have hne : a % N ≠ 0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
    have : (dzNOf N q J : ℤ) = a % N := by
      have : (a - 1) % N = a % N - 1 := by
        have : a - 1 = (a % N - 1) + N * (a / N) := by
          have := Int.emod_add_mul_ediv a N; linarith
        rw [this, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hnof]; simp only [ha] at this ⊢; omega
    have h2 : ((dzNOf N q J : ℕ) : ℝ) = ((a % N : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]; ring

end HRTSym
end
end
