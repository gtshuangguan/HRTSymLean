-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
import HRTSym.Provider.Thm31

/-!
# thm31

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Theorem 3.1** (L847-L850), read with the hypothesised configuration `Λ₀`. -/
theorem thm31 (a b : ℝ) (hab : a * b ≠ 0) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (0, -1), (a, b), (a, -b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.thm31 a b hab g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
