module

public import Mathlib
public import HRTSym.Infra.DZ.GridExceptions
public import HRTSym.Infra.DZ.WeightedAnnulus

public section
noncomputable section
namespace HRTSym

/-- The explicit exceptional count implies a relative-density error bound.
The assumptions `M ≤ P` and `1 ≤ ε M` absorb the endpoint terms. -/
theorem dz_block_error_density (s : Finset ℤ) (P M c : ℤ)
    (hM : 0 < M) (hMP : M ≤ P) (hc : IsCoprime c M)
    (u β ε L : ℝ) (hε : 0 ≤ ε) (hL : 0 < L)
    (hdensity : 1 ≤ ε * M)
    (happrox : |β - (c : ℝ) / M| * P ≤ ε)
    (hsub : s ⊆ Finset.Icc (-P) P)
    (hsep : ∀ j ∈ s, L ≤ |(j : ℝ)|) :
    |∑ j ∈ s, (Int.fract (u + β * j) -
        Int.fract (u + (c : ℝ) * j / M)) / j| ≤ 100 * ε * P / L := by
  have hP : 0 ≤ P := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hMPr : (M : ℝ) ≤ P := by exact_mod_cast hMP
  have hquot : ((P / M).toNat : ℝ) * M ≤ P := by
    have hq := Int.ediv_mul_le P (ne_of_gt hM)
    have hn : 0 ≤ P / M := Int.ediv_nonneg hP hM.le
    have he : ((P / M).toNat : ℤ) = P / M := Int.toNat_of_nonneg hn
    exact_mod_cast (show ((P / M).toNat : ℤ) * M ≤ P by rwa [he])
  have hceil : (⌈ε * (M : ℝ)⌉₊ : ℝ) ≤ 2 * (ε * M) :=
    Nat.ceil_le_two_mul (by linarith)
  have hcard : (s.card : ℝ) ≤ 3 * P := by
    have hs := Finset.card_le_card hsub
    have hi : (Finset.Icc (-P) P).card = (2 * P + 1).toNat := by
      rw [Int.card_Icc]; congr 1; ring
    rw [hi] at hs
    have hp2 : 0 ≤ 2 * P + 1 := by omega
    have hh : ((2 * P + 1).toNat : ℝ) = 2 * P + 1 := by
      exact_mod_cast Int.toNat_of_nonneg hp2
    have hs' : (s.card : ℝ) ≤ ((2 * P + 1).toNat : ℝ) := by exact_mod_cast hs
    rw [hh] at hs'
    linarith
  have ht : (2 * (((P / M).toNat : ℝ)) + 3) * M ≤ 5 * P := by
    nlinarith
  have hb : 2 * (⌈ε * (M : ℝ)⌉₊ : ℝ) + 2 ≤ 6 * (ε * M) := by
    linarith
  have herr := dz_rational_block_error s P M c hP hM hc u β ε L
    ⌈ε * (M : ℝ)⌉₊ hε hL (Nat.le_ceil _) happrox hsub hsep
  apply herr.trans
  apply div_le_div_of_nonneg_right _ hL.le
  push_cast
  have hexc : 3 * (2 * (⌈ε * (M : ℝ)⌉₊ : ℝ) + 2) *
      (2 * ((P / M).toNat : ℝ) + 3) ≤ 90 * ε * P := by
    calc
      _ ≤ 3 * (6 * (ε * M)) * (2 * ((P / M).toNat : ℝ) + 3) := by
        gcongr
      _ = 18 * ε * ((2 * ((P / M).toNat : ℝ) + 3) * M) := by ring
      _ ≤ 18 * ε * (5 * P) := by gcongr
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left hcard hε]

/-- The error block has the required quadratic dependence on the scale A.
In the application A bounds the ratio of successive reversed denominators. -/
theorem dz_scaled_block_error (s : Finset ℤ) (P M c : ℤ)
    (hM : 0 < M) (hMP : M ≤ P) (hc : IsCoprime c M)
    (u β A L : ℝ) (hA : 1 ≤ A) (hL : 0 < L)
    (hupper : (P : ℝ) ≤ A * Real.sqrt A * L)
    (happrox : |β - (c : ℝ) / M| * P ≤ Real.sqrt A / Real.sqrt M)
    (hsub : s ⊆ Finset.Icc (-P) P)
    (hsep : ∀ j ∈ s, L ≤ |(j : ℝ)|) :
    |∑ j ∈ s, (Int.fract (u + β * j) -
        Int.fract (u + (c : ℝ) * j / M)) / j| ≤
      100 * A ^ 2 / Real.sqrt M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsA : 1 ≤ Real.sqrt A := by
    simpa using Real.sqrt_le_sqrt hA
  have hsM1 : 1 ≤ Real.sqrt (M : ℝ) := by
    simpa using Real.sqrt_le_sqrt hMr
  have hsqM := Real.sq_sqrt (show (0 : ℝ) ≤ M by linarith)
  have hsqA := Real.sq_sqrt (show 0 ≤ A by linarith)
  have hdensity : 1 ≤ (Real.sqrt A / Real.sqrt (M : ℝ)) * M := by
    apply (le_of_mul_le_mul_right ?_ hsM)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hsM1 (show 0 ≤ Real.sqrt A by positivity)]
  have hb := dz_block_error_density s P M c hM hMP hc u β
    (Real.sqrt A / Real.sqrt M) L (by positivity) hL hdensity happrox hsub hsep
  apply hb.trans
  have heq : 100 * (Real.sqrt A / Real.sqrt (M : ℝ)) * P / L =
      (100 * Real.sqrt A * P / L) / Real.sqrt M := by
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hsM.le
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ 100 * Real.sqrt A * (A * Real.sqrt A * L) := by gcongr
    _ = 100 * (A * Real.sqrt A ^ 2 * L) := by ring
    _ = 100 * A ^ 2 * L := by rw [hsqA]; ring

end HRTSym
end
end
