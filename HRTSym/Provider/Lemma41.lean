module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.Lemma41
import HRTSym.Frozen.DZProp21

/-!
# Provider for `HRTSym.lemma41`

Lemma 4.1 from the sealed DZ Proposition 2.1 anchor via `HRTSym.lemma41_of_dz`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem lemma41 (a : ℝ) (ha : 0 < a) (hirr : Irrational a) (n : ℕ) (hn : 1 ≤ n)
    (c : ℤ → ℂ)
    (hP : ∃ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e (k * a * t) ≠ 0)
    (E : Set ℕ) (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((a.convergent k).den : ℝ) / (a.convergent (k + 1)).den ≤
        D * (((a.convergent j).den : ℝ) / (a.convergent (j + 1)).den))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ k ∈ E, 100 < (a.convergent k).den →
        ∃ Pset ⊆ Set.Icc (0 : ℝ) 1, MeasurableSet Pset ∧ ENNReal.ofReal (1 - ε) ≤ volume Pset ∧
          ∀ t₀ ∈ Pset, ∀ t₁ ∈ Pset,
            C₂ ≤ (∏ m ∈ Finset.Icc (-((a.convergent k).den : ℤ)) (-1),
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) /
                  (∏ m ∈ Finset.Icc (1 : ℤ) (a.convergent k).den,
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) ∧
            (∏ m ∈ Finset.Icc (-((a.convergent k).den : ℤ)) (-1),
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₁ + m))‖) /
                  (∏ m ∈ Finset.Icc (1 : ℤ) (a.convergent k).den,
                    ‖∑ j ∈ Finset.Icc (-(n : ℤ)) n, c j * e (j * a * (t₀ + m))‖) ≤ C₁ :=
  HRTSym.lemma41_of_dz HRTSym.dz_prop21 a ha hirr n hn c hP E D hE ε hε0 hε1

end HRTSym.Provider

end

end
