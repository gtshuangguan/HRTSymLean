-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt
import HRTSym.Provider.DZProp21

/-!
# dz_prop21

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **DZ Proposition 2.1** (DZ p.153, eqs. (1)-(5); cited at L501-L505). `N_k`, `p_k` are the
denominators and numerators of the regular continued-fraction convergents of `α`; `E` and `D`
satisfy DZ (3), with `j` from 1 as at L484 (DZ print no lower limit; the readings agree up to
`D`). The constants depend on `α`, `E`, `D`, `δ`, not on `k` or `x`. -/
theorem dz_prop21 (α : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1) (E : Set ℕ)
    (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, Odd k → 100 < (α.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (α.convergent k).den ≤ distInt x / (α.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (α.convergent k).den,
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) * α) ∧
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) / ((α.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ≤ c₁ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.dz_prop21 α hα hα0 hα1 E D hE δ hδ0 hδ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
