-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
import HRTSym.Provider.ThmA

/-!
# thmA

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Theorem A** (L234-L244). -/
theorem thmA (F : Finset ℤ) (hF : F.Nonempty) (a : ℝ) (ha : a ≠ 0) (b₁ b₂ : ℝ)
    (hb : b₁ ≠ b₂) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
        tfShift (z : ℝ × ℝ) g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.thmA F hF a ha b₁ b₂ hb g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
