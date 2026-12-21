module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.Covariance

/-!
# Reduction of the translated parallelogram configuration to Corollary B.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

theorem corCounterexampleConfig_of_corB
    (hB : ∀ (g : L2R), g ≠ 0 →
      (∀ᵐ t ∂volume, (g t).im = 0) →
      ∀ (s a b : ℝ), a * b * s ≠ 0 →
      LinearIndependent ℂ
        (fun z : ↥({(0, 0), (0, 1), (s, 0), (a, b)} : Finset (ℝ × ℝ)) =>
          tfShift (z : ℝ × ℝ) g))
    (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hreal : ∀ᵐ t ∂volume, (g t).im = 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (α, β / 2), (α + 1, β / 2), (α, (β + 1) / 2)} :
          Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) := by
  classical
  let Λ : Finset (ℝ × ℝ) :=
    {(0, 0), (α, β / 2), (α + 1, β / 2), (α, (β + 1) / 2)}
  let ν : ℝ × ℝ := (-α, -β / 2)
  let A : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 / 2, 2 * z.2)
  let B : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (1 / 2, 0), (-α / 2, -β)}
  let Λt := Λ.image (fun z => z + ν)
  let g' := dilation 2 (by norm_num) g
  have hg' : g' ≠ 0 := by
    intro h
    apply hg
    apply (dilation 2 (by norm_num)).injective
    simpa [g'] using h
  have hreal' : ∀ᵐ t ∂volume, (g' t).im = 0 := by
    exact dilation_preserves_real 2 (by norm_num) g hreal
  have habs : (-α / 2) * (-β) * (1 / 2) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact div_ne_zero (neg_ne_zero.mpr hα) (by norm_num)
      · exact neg_ne_zero.mpr hβ
    · norm_num
  have hB' : LinearIndependent ℂ
      (fun z : ↥B => tfShift (z : ℝ × ℝ) g') := by
    simpa [B] using hB g' hg' hreal' (1 / 2) (-α / 2) (-β) habs
  have hfin : Λt.image A = B := by
    ext p
    simp [Λt, Λ, ν, A, B, Prod.ext_iff]
    <;> ring_nf <;> tauto
  have hcov : ∀ z ∈ (↑Λt : Set (ℝ × ℝ)),
      (dilation 2 (by norm_num)) (tfShift z g) =
        (1 : ℂ) • tfShift (A z) g' := by
    intro z hz
    dsimp [g', A]
    simpa using dilation_tfShift 2 (by norm_num) z.1 z.2 g
  have hunit : ∀ z ∈ (↑Λt : Set (ℝ × ℝ)), ‖(1 : ℂ)‖ = 1 := by
    intro z hz
    norm_num
  have hAinj : Set.InjOn A (↑Λt : Set (ℝ × ℝ)) := by
    intro z hz w hw hzw
    rcases z with ⟨x, y⟩
    rcases w with ⟨u, v⟩
    change (x / 2, 2 * y) = (u / 2, 2 * v) at hzw
    simp only [Prod.mk.injEq] at hzw
    rcases hzw with ⟨h₁, h₂⟩
    simp only [Prod.mk.injEq]
    constructor <;> linarith
  have htransport := w4_transport_linearIndependent
    (dilation 2 (by norm_num)) g A (fun _ => 1) hcov hunit hAinj
  have htarget : A '' (↑Λt : Set (ℝ × ℝ)) = (↑B : Set (ℝ × ℝ)) := by
    rw [show A '' (↑Λt : Set (ℝ × ℝ)) = (↑(Λt.image A) : Set (ℝ × ℝ)) by
      ext p
      simp]
    exact congrArg (fun s : Finset (ℝ × ℝ) => (s : Set (ℝ × ℝ))) hfin
  let fB : {z : ℝ × ℝ // z ∈ (B : Set (ℝ × ℝ))} → {z : ℝ × ℝ // z ∈ B} :=
    fun z => ⟨z.1, by simpa using z.2⟩
  have hfB : Function.Injective fB := by
    intro x y h
    apply Subtype.ext
    exact congrArg Subtype.val h
  have hT : LinearIndependent ℂ
      (fun z : ↥(A '' (↑Λt : Set (ℝ × ℝ))) => tfShift (z : ℝ × ℝ) g') := by
    rw [htarget]
    simpa [Function.comp_def, fB] using hB'.comp fB hfB
  have htranslated : LinearIndependent ℂ
      (fun z : ↥Λt => tfShift (z : ℝ × ℝ) g) := htransport.mpr hT
  exact (linearIndependent_tfShift_translate Λ ν g).mp htranslated

end HRTSym

end

end
