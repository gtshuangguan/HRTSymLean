module

public import Mathlib
public import HRTSym.Infra.DZ.ResidueAnnulus
public import HRTSym.Infra.DZ.SignedBlock
public import HRTSym.Infra.DZ.Geometric

public section
noncomputable section
namespace HRTSym

/-- The rational block estimate, with its residue-sum premise discharged.
The lower cutoff may be chosen independently of the upper cutoff. -/
theorem dz_weighted_annulus (L P M c : ℤ) (u : ℝ)
    (hL : 0 < L) (hP : 0 ≤ P) (hM : 0 < M) :
    |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => L ≤ |j|),
        Int.fract (u + (c : ℝ) * j / M) / j| ≤ 2 * M / (L : ℝ) := by
  have h := dz_weighted_residue_sum
    ((Finset.Icc (-P) P).filter (fun j => L ≤ |j|)) M hM u c
    (2 / (L : ℝ)) (by positivity) (by
      intro r hr
      obtain ⟨hr0, hrM⟩ := Finset.mem_Ico.mp hr
      have hrmod : r % M = r := Int.emod_eq_of_lt hr0 hrM
      have hb := dz_residue_harmonic L P M r hL hP hM
      simpa only [Finset.filter_filter, hrmod] using hb)
  convert h using 1; ring

end HRTSym
end
end
