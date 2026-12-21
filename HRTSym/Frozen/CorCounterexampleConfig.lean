-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
import HRTSym.Provider.CorCounterexampleConfig

/-!
# corCounterexampleConfig

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Counterexample configurations `Λ_{α,β}` (L307-L325): no dependence with a nonzero
real-valued window. The hypotheses `α ≠ 0`, `β ≠ 0` are not printed at L307-L325; they are
what Corollary B needs after the dilation (`s = 1/2`, `a = -α/2`, `b = -β`) (ruling D-2). -/
theorem corCounterexampleConfig (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hreal : ∀ᵐ t ∂volume, (g t).im = 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (α, β / 2), (α + 1, β / 2), (α, (β + 1) / 2)} :
          Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.corCounterexampleConfig α β hα hβ g hg hreal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
