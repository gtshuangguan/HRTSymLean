module

public import Mathlib
public import HRTSym.Frozen.Defs.DistInt

public section
noncomputable section
namespace HRTSym

lemma dz_distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa [distInt] using (round_le x 0)

/-- Separation from all grid points, including the origin, separates the
rescaled point from the integer lattice. -/
theorem dz_grid_separation (N : ℕ) (hN : 0 < N) (x δ : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ≤ distInt x)
    (hsep : ∀ n ∈ Finset.Icc 1 N,
      δ / (N : ℝ) ≤ distInt (x - (n : ℝ) / N)) :
    δ ≤ distInt ((N : ℝ) * x) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNx : 0 ≤ (N : ℝ) * x := mul_nonneg hNr.le hx.1
  have hNxN : (N : ℝ) * x ≤ N := by nlinarith [hx.2]
  let r := round ((N : ℝ) * x)
  have hr0 : 0 ≤ r := by
    have hr := sub_half_lt_round ((N : ℝ) * x)
    have hh : (-1 : ℝ) < (r : ℝ) := by dsimp [r]; linarith
    have : (-1 : ℤ) < r := by exact_mod_cast hh
    omega
  have hrN : r ≤ (N : ℤ) := by
    have hr := round_le_add_half ((N : ℝ) * x)
    have hh : (r : ℝ) < ((N : ℤ) : ℝ) + 1 := by dsimp [r]; push_cast; linarith
    have : r < (N : ℤ) + 1 := by exact_mod_cast hh
    omega
  let m := r.toNat
  have hm : (m : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmN : m ≤ N := by
    have : (m : ℤ) ≤ N := by omega
    exact_mod_cast this
  have hmr : (m : ℝ) = (r : ℝ) := by exact_mod_cast hm
  change δ ≤ |(N : ℝ) * x - (r : ℝ)|
  rw [← hmr]
  by_cases hm0 : m = 0
  · rw [hm0]
    simp only [Nat.cast_zero, sub_zero, abs_of_nonneg hNx]
    have hh := hδ.trans (dz_distInt_le_abs x)
    rw [abs_of_nonneg hx.1] at hh
    nlinarith [hx.1]
  · have hs := (hsep m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)).trans
      (dz_distInt_le_abs (x - (m : ℝ) / N))
    have he : |(N : ℝ) * x - (m : ℝ)| =
        (N : ℝ) * |x - (m : ℝ) / N| := by
      calc
        _ = |(N : ℝ) * (x - (m : ℝ) / N)| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos hNr]
    rw [he]
    have hh := (div_le_iff₀ hNr).mp hs
    nlinarith

end HRTSym
end
end
