module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift

/-!
# extensionFailureSet

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Definition 5.1 (L1604): the extension-failure set
`𝓔(g,Λ₃) = {λ ∈ ℝ² : π(λ) g ∈ span 𝒢(g,Λ₃)}`. -/
def extensionFailureSet (g : L2R) (Λ₃ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {l | tfShift l g ∈ Submodule.span ℂ ((fun z => tfShift z g) '' (Λ₃ : Set (ℝ × ℝ)))}

end HRTSym

end

end
