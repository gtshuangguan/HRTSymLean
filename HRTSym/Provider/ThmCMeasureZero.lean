module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Infra.LineSets
public import HRTSym.Infra.EConstraints
import HRTSym.Frozen.ThmA
import HRTSym.Frozen.ThmCIsCompact

/-!
# Provider for `HRTSym.thmC_measure_zero`

Proof of the frozen anchor `HRTSym/Frozen/ThmCMeasureZero.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thmC_measure_zero (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) :
    volume (extensionFailureSet g Λ₃) = 0 :=
  HRTSym.measure_zero_of_C1 (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1

end HRTSym.Provider

end

end
