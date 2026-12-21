module

public import Mathlib
public import HRTSym.Frozen.Defs.DistInt
public import HRTSym.Infra.DZ.Perm

public section
noncomputable section
namespace HRTSym

lemma dz_distInt_sub_int (y : ℝ) (m : ℤ) : distInt (y - m) = distInt y := by
  unfold distInt
  rw [round_sub_intCast]; push_cast; congr 1; ring

lemma dz_distInt_add_int (y : ℝ) (m : ℤ) : distInt (y + m) = distInt y := by
  have := dz_distInt_sub_int y (-m); simpa using this

/-- The grid hypothesis transfers along `n ↦ n p mod N`. -/
lemma dz_grid_sep_perm (N p : ℕ) (hN : 0 < N) (x δ : ℝ)
    (hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N))
    (n : ℕ) : δ / N ≤ distInt (x - (n : ℝ) * p / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem := dzNOf_mem N 1 hN ((n : ℤ) * p)
  obtain ⟨m, hm⟩ := dzNOf_modEq N 1 hN ((n : ℤ) * p)
  have h1 : ((dzNOf N 1 ((n : ℤ) * p) : ℕ) : ℝ) - (n : ℝ) * p = N * m := by
    have : (((dzNOf N 1 ((n : ℤ) * p) : ℕ) : ℤ) : ℝ) - ((1 : ℕ) * ((n : ℤ) * p) : ℤ) = N * m := by
      exact_mod_cast hm
    simpa using this
  have : x - (n : ℝ) * p / N = (x - ((dzNOf N 1 ((n : ℤ) * p) : ℕ) : ℝ) / N) + (m : ℝ) := by
    have : (n : ℝ) * p = ((dzNOf N 1 ((n : ℤ) * p) : ℕ) : ℝ) - N * m := by linarith
    rw [this]; field_simp; ring
  rw [this, dz_distInt_add_int]
  exact hsepg _ hmem

end HRTSym
end
end
