module

public import Mathlib

/-!
# distInt

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Distance to the nearest integer, `⟨x⟩ = dist(x, ℤ)`. -/
def distInt (x : ℝ) : ℝ := |x - round x|

end HRTSym

end

end
