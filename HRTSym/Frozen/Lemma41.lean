-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.E
import HRTSym.Provider.Lemma41

/-!
# lemma41

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Lemma 4.1** (`Sec6`, L1253-L1270), with `𝒩(a) = {N_k : k ∈ E, N_k > 100}` (L475-L497)
for any `E`, `D` as at L484-L489. Subsumes Lemma 2.4 (`Sec3`). -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.lemma41 a ha hirr n hn c hP E D hE ε hε0 hε1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
