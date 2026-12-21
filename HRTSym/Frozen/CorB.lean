-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
import HRTSym.Provider.CorB

/-!
# corB

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Corollary B** (L289-L297). -/
theorem corB (g : L2R) (hg : g ≠ 0) (hreal : ∀ᵐ t ∂volume, (g t).im = 0) (s a b : ℝ)
    (habs : a * b * s ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (s, 0), (a, b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.corB g hg hreal s a b habs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
