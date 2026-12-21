module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Frozen.Defs.BesicovitchCompactSubsets
public import HRTSym.Frozen.Defs.MarstrandSlicing
public import HRTSym.Infra.LineSets
public import HRTSym.Infra.EConstraints
import HRTSym.Frozen.ThmA
import HRTSym.Frozen.ThmCIsCompact

/-!
# Provider for `HRTSym.thmC_dimH_le_one_of_marstrand`

Proof of the frozen anchor `HRTSym/Frozen/ThmCDimH.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thmC_dimH_le_one_of_marstrand (hBes : BesicovitchCompactSubsets)
    (hMar : MarstrandSlicing) (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) :
    dimH (extensionFailureSet g Λ₃) ≤ 1 :=
  HRTSym.dimH_le_one_of_C1 hBes hMar (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1

end HRTSym.Provider

end

end
