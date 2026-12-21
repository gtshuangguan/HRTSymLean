-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Frozen.Defs.BesicovitchCompactSubsets
public import HRTSym.Frozen.Defs.MarstrandSlicing
import HRTSym.Provider.ThmCDimH

/-!
# thmC_dimH_le_one_of_marstrand

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Theorem C**, part 3: Hausdorff dimension at most one, relative to Besicovitch's
subset theorem and Marstrand's slicing theorem (ruling S-3). -/
theorem thmC_dimH_le_one_of_marstrand (hBes : BesicovitchCompactSubsets)
    (hMar : MarstrandSlicing) (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) :
    dimH (extensionFailureSet g Λ₃) ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.thmC_dimH_le_one_of_marstrand hBes hMar g hg Λ₃ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
