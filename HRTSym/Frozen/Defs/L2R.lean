module

public import Mathlib

/-!
# L2R

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- `L²(ℝ)`, complex-valued, Lebesgue measure. -/
abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

end HRTSym

end

end
