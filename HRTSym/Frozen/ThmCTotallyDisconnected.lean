-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
import HRTSym.Provider.ThmCTotallyDisconnected

/-!
# thmC_totallyDisconnected

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Theorem C**, part 4: `𝓔(g,Λ₃)` is totally disconnected. -/
theorem thmC_totallyDisconnected (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) :
    IsTotallyDisconnected (extensionFailureSet g Λ₃) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.thmC_totallyDisconnected g hg Λ₃ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
