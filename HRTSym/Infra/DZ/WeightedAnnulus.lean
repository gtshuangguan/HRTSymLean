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

/-- Choosing L at or above M sqrt(M) gives the main-block decay needed
for the geometric summation in DZ (13). -/
theorem dz_weighted_annulus_sqrt (L P M c : ℤ) (u : ℝ)
    (hL : 0 < L) (hP : 0 ≤ P) (hM : 0 < M)
    (hscale : (M : ℝ) * Real.sqrt M ≤ L) :
    |∑ j ∈ (Finset.Icc (-P) P).filter (fun j => L ≤ |j|),
        Int.fract (u + (c : ℝ) * j / M) / j| ≤ 2 / Real.sqrt M := by
  apply (dz_weighted_annulus L P M c u hL hP hM).trans
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr
  apply (div_le_div_iff₀ (by exact_mod_cast hL) hs).mpr
  nlinarith

/-- The sum of all rational main blocks is uniform under two-step growth.
No bound on the number of blocks is needed. -/
theorem dz_rational_blocks_sum (q L P c : ℕ → ℤ) (u : ℝ) (K : ℕ)
    (hq : ∀ i, 0 < q i)
    (hmono : ∀ i, q i ≤ q (i + 1))
    (hgrowth : ∀ i, 2 * q i ≤ q (i + 2))
    (hL : ∀ i < K, 0 < L i) (hP : ∀ i < K, 0 ≤ P i)
    (hscale : ∀ i < K, (q i : ℝ) * Real.sqrt (q i) ≤ L i) :
    (∑ i ∈ Finset.range K,
      |∑ j ∈ (Finset.Icc (-P i) (P i)).filter (fun j => L i ≤ |j|),
        Int.fract (u + (c i : ℝ) * j / q i) / j|) ≤
      16 / Real.sqrt (q 0 : ℝ) := by
  have hs := dz_inv_sqrt_sum (fun i => (q i : ℝ)) K
    (fun i => by exact_mod_cast hq i)
    (fun i => by exact_mod_cast hmono i)
    (fun i => by exact_mod_cast hgrowth i)
  calc
    _ ≤ ∑ i ∈ Finset.range K, 2 / Real.sqrt (q i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact dz_weighted_annulus_sqrt (L i) (P i) (q i) (c i) u
        (hL i hi') (hP i hi') (hq i) (hscale i hi')
    _ = 2 * ∑ i ∈ Finset.range K, (Real.sqrt (q i : ℝ))⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ 2 * (8 * (Real.sqrt (q 0 : ℝ))⁻¹) := by linarith
    _ = _ := by ring

end HRTSym
end
end
