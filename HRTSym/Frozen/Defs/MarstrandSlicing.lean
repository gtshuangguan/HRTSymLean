module

public import Mathlib

/-!
# MarstrandSlicing

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Marstrand's slicing theorem, in the existence form used at L1740: a compact planar set
with `0 < 𝓗^t(K) < ∞`, `1 < t ≤ 2`, has a line slice of Hausdorff dimension `t - 1`
(Marstrand 1954; Mattila, Thm 10.10). Sup metric as for `BesicovitchCompactSubsets`. -/
def MarstrandSlicing : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (t : ℝ), 1 < t → t ≤ 2 → IsCompact K → 0 < μH[t] K → μH[t] K < ⊤ →
    ∃ p v : ℝ × ℝ, v ≠ 0 ∧
      dimH (K ∩ {x | ∃ s : ℝ, x = p + s • v}) = ENNReal.ofReal (t - 1)

end HRTSym

end

end
