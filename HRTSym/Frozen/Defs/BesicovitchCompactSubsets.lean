module

public import Mathlib

/-!
# BesicovitchCompactSubsets

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Besicovitch's subset theorem (Besicovitch 1952) for compact sets in the plane (used at
L1736). Stated on `ℝ × ℝ` (sup metric), bi-Lipschitz equivalent to the Euclidean plane
(ruling D-3). -/
def BesicovitchCompactSubsets : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (t : ℝ), 0 ≤ t → IsCompact K → μH[t] K = ⊤ →
    ∃ K' ⊆ K, IsCompact K' ∧ 0 < μH[t] K' ∧ μH[t] K' < ⊤

end HRTSym

end

end
