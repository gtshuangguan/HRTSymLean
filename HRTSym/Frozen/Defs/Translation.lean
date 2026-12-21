module

public import Mathlib
public import HRTSym.Frozen.Defs.L2R

/-!
# translation

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Translation `T_a f(t) = f(t - a)`. -/
def translation (a : ℝ) : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t => t - a) (measurePreserving_sub_right volume a)

end HRTSym

end

end
