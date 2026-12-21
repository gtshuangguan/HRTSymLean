module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt
public import HRTSym.Infra.DZ.Setup
public import HRTSym.Infra.DZ.Analytic
public import HRTSym.Infra.DZ.Taylor
public import HRTSym.Infra.DZ.Elementary

public section
noncomputable section
namespace HRTSym

/-- Phase perturbation `h_n = α n - n p/N`. -/
def dzh (N p : ℕ) (α : ℝ) (n : ℕ) : ℝ := α * n - (n : ℝ) * p / N

/-- The ratio perturbation `z_n`. -/
def dzz (N p : ℕ) (α x : ℝ) (n : ℕ) : ℂ :=
  (1 - e (dzh N p α n)) / (e (x - (n : ℝ) * p / N) - 1)

lemma dzh_def (N p : ℕ) (α : ℝ) (n : ℕ) :
    dzh N p α n = α * n - (n : ℝ) * p / N := by
  unfold dzh; rfl

lemma dzz_eq (N p : ℕ) (α x : ℝ) (n : ℕ) :
    dzz N p α x n = (1 - e (dzh N p α n)) / (e (x - (n : ℝ) * p / N) - 1) := by
  unfold dzz; rfl

lemma dzh_eq (N p : ℕ) (hN : 0 < N) (α t : ℝ) (hαt : α = p / N + t / N ^ 2) (n : ℕ) :
    dzh N p α n = n * t / N ^ 2 := by
  have hNr : (0 : ℝ) ≠ N := by exact_mod_cast hN.ne
  unfold dzh; rw [hαt]; field_simp; ring

lemma dzh_abs_le (N p : ℕ) (hN : 0 < N) (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1)
    (hαt : α = p / N + t / N ^ 2) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    |dzh N p α n| ≤ 1 / (N * μ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  rw [dzh_eq N p hN α t hαt, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  have htm : |t| = 1 / μ := by field_simp; linarith
  rw [htm]
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast h2
  have hμ0 : 0 < μ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (n : ℝ) * (1 / μ) * (N * μ) = n * N := by field_simp
    _ ≤ N * N := by nlinarith
    _ = 1 * (N : ℝ) ^ 2 := by ring

lemma dzh_abs_le' (N p : ℕ) (hN : 0 < N) (α t μ : ℝ) (hμ : 1 ≤ μ) (ht : |t| * μ = 1)
    (hαt : α = p / N + t / N ^ 2) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    |dzh N p α n| ≤ 1 / N := by
  have := dzh_abs_le N p hN α t μ hμ ht hαt n hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine this.trans ?_
  apply one_div_le_one_div_of_le hNr
  nlinarith

/-- The reduced phase `y*_n = (N x - J_n)/N`. -/
lemma dz_ystar (N p : ℕ) (hN : 0 < N) (x : ℝ) (n : ℕ) :
    ((N : ℝ) * x - dzJrep N p x n) / N =
      x - (n : ℝ) * p / N - (round (x - (n : ℝ) * p / N) : ℤ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [dzJrep_eq]; push_cast; field_simp; ring

lemma dz_e_ystar (N p : ℕ) (hN : 0 < N) (x : ℝ) (n : ℕ) :
    e (((N : ℝ) * x - dzJrep N p x n) / N) = e (x - (n : ℝ) * p / N) := by
  rw [dz_ystar N p hN x n, dz_e_sub_int]

/-- Ratio of consecutive factors is `‖1 + z_n‖`. -/
lemma dz_ratio_eq (N p : ℕ) (hN : 0 < N) (α x δ : ℝ)
    (hδ : 0 < δ) (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))
    (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ‖e x - e (α * n)‖ / ‖e x - e ((n : ℝ) * p / N)‖ = ‖1 + dzz N p α x n‖ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < distInt (x - (n : ℝ) * p / N) :=
    lt_of_lt_of_le (by positivity) (dz_grid_sep_perm N p hN x δ hsepg n)
  have hne : e (x - (n : ℝ) * p / N) ≠ 1 := by
    intro h
    have := dz_chord_lower (x - (n : ℝ) * p / N) 0
    simp only [sub_zero] at this
    have h0 : e 0 = 1 := by simp [e]
    rw [h0, h] at this
    simp at this
    linarith
  have := dz_ratio_identity x (α * n) ((n : ℝ) * p / N) hne
  rw [← norm_div, this]
  unfold dzz dzh; rfl

lemma dz_z_bound (N p : ℕ) (hN : 0 < N) (α x δ : ℝ)
    (hδ : 0 < δ) (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))
    (n : ℕ) :
    ‖dzz N p α x n‖ ≤
      (Real.pi / 2) * (N * |dzh N p α n|) / |(N : ℝ) * x - dzJrep N p x n| := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < distInt (x - (n : ℝ) * p / N) :=
    lt_of_lt_of_le (by positivity) (dz_grid_sep_perm N p hN x δ hsepg n)
  have h := dz_ratio_error_bound x (α * n) ((n : ℝ) * p / N) hd
  have hdist := dzJrep_dist N p hN x n
  unfold dzz
  have : α * n - (n : ℝ) * p / N = dzh N p α n := rfl
  rw [this] at h
  refine h.trans (le_of_eq ?_)
  rw [hdist]
  field_simp
  ring

end HRTSym
end
end
