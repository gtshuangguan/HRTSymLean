module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Infra.LineSets
public import HRTSym.Infra.EConstraints
import HRTSym.Frozen.ThmA
import HRTSym.Frozen.ThmCIsCompact

/-!
# Provider for `HRTSym.thmC_totallyDisconnected`

Proof of the frozen anchor `HRTSym/Frozen/ThmCTotallyDisconnected.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thmC_totallyDisconnected (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) :
    IsTotallyDisconnected (extensionFailureSet g Λ₃) :=
  HRTSym.isTotallyDisconnected_of_C1_C2 (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1 (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).2

end HRTSym.Provider

end

end
