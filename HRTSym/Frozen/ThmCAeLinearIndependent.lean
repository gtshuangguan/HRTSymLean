-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
import HRTSym.Provider.ThmCAeLinearIndependent

/-!
# thmC_ae_linearIndependent

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- **Theorem C**, part 5: for each fixed nonzero `g`, `𝒢(g,Λ)` is linearly independent for
Lebesgue-almost every ordered four-point configuration in `(ℝ²)⁴` (`volume` is the product
Lebesgue measure `Measure.pi`). -/
theorem thmC_ae_linearIndependent (g : L2R) (hg : g ≠ 0) :
    ∀ᵐ μ : Fin 4 → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (μ i) g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRTSym.Provider.thmC_ae_linearIndependent g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRTSym

end

end
-- FROZEN_ANCHOR_SUFFIX_END
