module

public import Mathlib
public import HRTSym.Infra.DZ.Perm
public import HRTSym.Infra.DZ.Phase

public section
noncomputable section
namespace HRTSym

/-- Offset of the grid index from the integer nearest `N x`. -/
def dzj (N p : ℕ) (x : ℝ) (n : ℕ) : ℤ := dzJrep N p x n - round ((N : ℝ) * x)

lemma dzj_eq (N p : ℕ) (x : ℝ) (n : ℕ) :
    dzj N p x n = dzJrep N p x n - round ((N : ℝ) * x) := by
  unfold dzj; rfl

lemma dz_theta_abs (N : ℕ) (x : ℝ) : |(N : ℝ) * x - round ((N : ℝ) * x)| ≤ 1 / 2 := by
  have := abs_sub_round ((N : ℝ) * x); exact this

lemma dz_dist_theta (N p : ℕ) (x : ℝ) (n : ℕ) :
    |(N : ℝ) * x - dzJrep N p x n| =
      |((N : ℝ) * x - round ((N : ℝ) * x)) - dzj N p x n| := by
  unfold dzj; push_cast; congr 1; ring

lemma dzj_abs_lower (N p : ℕ) (x : ℝ) (n : ℕ) :
    |(dzj N p x n : ℝ)| - 1 / 2 ≤ |(N : ℝ) * x - dzJrep N p x n| := by
  rw [dz_dist_theta]
  have h1 := dz_theta_abs N x
  have h2 := abs_sub_abs_le_abs_sub (dzj N p x n : ℝ) ((N : ℝ) * x - round ((N : ℝ) * x))
  have h3 := abs_sub_comm (dzj N p x n : ℝ) ((N : ℝ) * x - round ((N : ℝ) * x))
  linarith

lemma dzj_inj (N p q : ℕ) (hN : 0 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1) (x : ℝ) :
    Set.InjOn (dzj N p x) (Finset.Icc 1 N : Set ℕ) := by
  intro n hn n' hn' h
  apply dzJrep_inj N p q hN hpq x n n' hn hn'
  unfold dzj at h; omega

section
variable (N p q : ℕ) (hN : 100 < N) (hpq : (N : ℤ) ∣ (p : ℤ) * q - 1) (x : ℝ)

include hN hpq

lemma dz_key (P0 : ℤ) (hP0 : 10 * P0 ≤ N) (j : ℤ) (hj : |j| ≤ P0) :
    dzJrep N p x (dzNOf N q (round ((N : ℝ) * x) + j)) = round ((N : ℝ) * x) + j := by
  have hN0 : 0 < N := by omega
  have hNr : (100 : ℝ) < N := by exact_mod_cast hN
  have hP0r : 10 * (P0 : ℝ) ≤ N := by exact_mod_cast hP0
  apply dzJrep_NOf N p q hN0 hpq x
  have h1 := dz_theta_abs N x
  have hjr : |(j : ℝ)| ≤ P0 := by exact_mod_cast hj
  have : (N : ℝ) * x - ((round ((N : ℝ) * x) + j : ℤ) : ℝ) =
      ((N : ℝ) * x - round ((N : ℝ) * x)) - j := by push_cast; ring
  rw [this]
  calc _ ≤ |(N : ℝ) * x - round ((N : ℝ) * x)| + |(j : ℝ)| := abs_sub _ _
    _ < N / 2 := by linarith

lemma dz_dzj_NOf (P0 : ℤ) (hP0 : 10 * P0 ≤ N) (j : ℤ) (hj : |j| ≤ P0) :
    dzj N p x (dzNOf N q (round ((N : ℝ) * x) + j)) = j := by
  unfold dzj; rw [dz_key N p q hN hpq x P0 hP0 j hj]; ring

/-- Reindexing of an `n`-sum over the middle range by the offset `j`. -/
theorem dz_reindex (P0 L : ℤ) (hP0 : 10 * P0 ≤ N) (G : ℕ → ℝ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => L < |dzj N p x n| ∧ |dzj N p x n| ≤ P0), G n =
      ∑ j ∈ (Finset.Icc (-P0) P0).filter (fun j => L < |j|),
        G (dzNOf N q (round ((N : ℝ) * x) + j)) := by
  have hN0 : 0 < N := by omega
  have hNr : (100 : ℝ) < N := by exact_mod_cast hN
  have hP0r : 10 * (P0 : ℝ) ≤ N := by exact_mod_cast hP0
  have key : ∀ j : ℤ, |j| ≤ P0 → dzJrep N p x (dzNOf N q (round ((N : ℝ) * x) + j)) = round ((N : ℝ) * x) + j :=
    fun j hj => dz_key N p q hN hpq x P0 hP0 j hj
  have hback : ∀ n ∈ Finset.Icc 1 N,
      dzNOf N q (round ((N : ℝ) * x) + dzj N p x n) = n := by
    intro n hn
    have e : round ((N : ℝ) * x) + dzj N p x n = dzJrep N p x n := by unfold dzj; ring
    rw [e]; exact dzNOf_Jrep N p q hN0 hpq x n hn
  apply Finset.sum_nbij' (fun n => dzj N p x n) (fun j => dzNOf N q (round ((N : ℝ) * x) + j))
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨abs_le.mp hn.2.2, hn.2.1⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have hjP : |j| ≤ P0 := abs_le.mpr hj.1
    have hmem := dzNOf_mem N q hN0 (round ((N : ℝ) * x) + j)
    have : dzj N p x (dzNOf N q (round ((N : ℝ) * x) + j)) = j := by
      unfold dzj; rw [key j hjP]; ring
    rw [this]
    exact ⟨Finset.mem_Icc.mp hmem, hj.2, hjP⟩
  · intro n hn
    exact hback n (Finset.mem_filter.mp hn).1
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hjP : |j| ≤ P0 := abs_le.mpr hj.1
    show dzj N p x (dzNOf N q (round ((N : ℝ) * x) + j)) = j
    unfold dzj; rw [key j hjP]; ring
  · intro n hn
    show G n = G (dzNOf N q (round ((N : ℝ) * x) + dzj N p x n))
    rw [hback n (Finset.mem_filter.mp hn).1]

end

end HRTSym
end
end
