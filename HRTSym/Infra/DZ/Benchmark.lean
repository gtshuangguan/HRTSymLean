module

public import Mathlib
public import HRTSym.Infra.DZ.Elementary
public import HRTSym.Infra.DZ.Grid
public import HRTSym.Infra.DZ.RootProduct

public section
noncomputable section
namespace HRTSym

/-- Quantitative benchmark bounds from the full grid separation in (4). -/
theorem dz_benchmark (p N : ℕ) (hN : 0 < N) (hp : p.Coprime N)
    (x δ : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ≤ distInt x)
    (hsep : ∀ n ∈ Finset.Icc 1 N,
      δ / (N : ℝ) ≤ distInt (x - (n : ℝ) / N)) :
    4 * δ ≤ (∏ n ∈ Finset.Icc 1 N, ‖e x - e ((n : ℝ) * p / N)‖) ∧
      (∏ n ∈ Finset.Icc 1 N, ‖e x - e ((n : ℝ) * p / N)‖) ≤ 2 := by
  rw [dz_root_product x p N hN hp]
  have hl := dz_chord_lower ((N : ℝ) * x) 0
  have hu := dz_chord_upper ((N : ℝ) * x) 0
  have hg := dz_grid_separation N hN x δ hx hδ hsep
  simp only [sub_zero, e, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hl hu
  constructor
  · have hl' : 4 * distInt ((N : ℝ) * x) ≤ ‖e ((N : ℝ) * x) - 1‖ := by
      simpa [e] using hl
    linarith
  · simpa [e] using hu

end HRTSym
end
end
