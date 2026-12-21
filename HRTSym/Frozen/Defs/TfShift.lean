module

public import Mathlib
public import HRTSym.Frozen.Defs.Translation
public import HRTSym.Frozen.Defs.Modulation

/-!
# tfShift

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- The time-frequency shift `π(a,b) = M_b T_a`, `π(a,b) f(t) = e^{2πibt} f(t - a)`. -/
def tfShift (z : ℝ × ℝ) : L2R →ₗᵢ[ℂ] L2R :=
  (modulation z.2).comp (translation z.1)

end HRTSym

end

end
