module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Infra.TfShiftBasic
public import HRTSym.Infra.ExpPoly

/-!
# Almost-everywhere independence of four shifts

Tonelli recursion: adding one point `x` in front of an independent tuple `y`, the bad `x`
form a closed set whose vertical sections are finite (vertical-line independence), hence null.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRTSym

/-- The parameter set where the shifts indexed by a finite tuple are dependent. -/
def w8DependenceSet (n : ℕ) (g : L2R) : Set (Fin n → ℝ × ℝ) :=
  {μ | ¬ LinearIndependent ℂ (fun i => tfShift (μ i) g)}

theorem w8_measurableSet_dependenceSet (n : ℕ) (g : L2R) :
    MeasurableSet (w8DependenceSet n g) := by
  classical
  let v : (Fin n → ℝ × ℝ) → Fin n → L2R := fun μ i => tfShift (μ i) g
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    exact (continuous_tfShift_apply g).comp (continuous_apply i)
  have hgram : Continuous (fun μ => Matrix.gram ℂ (v μ)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_inner.comp
      (((continuous_apply i).comp hv).prodMk ((continuous_apply j).comp hv))
  have hdet : Continuous (fun μ => (Matrix.gram ℂ (v μ)).det) := hgram.matrix_det
  have hset : w8DependenceSet n g =
      (fun μ => (Matrix.gram ℂ (v μ)).det) ⁻¹' ({0} : Set ℂ) := by
    ext μ
    change (¬ LinearIndependent ℂ (v μ)) ↔ (Matrix.gram ℂ (v μ)).det = 0
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
    simp
  rw [hset]
  exact (isClosed_singleton.preimage hdet).measurableSet

/-- Tonelli's null-section implication, new point in coordinate zero. -/
theorem w8_measure_zero_pi_of_sections {n : ℕ}
    (s : Set (Fin (n + 1) → ℝ × ℝ)) (hs : MeasurableSet s)
    (hsec : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ × ℝ)),
      volume {x : ℝ × ℝ | (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 1) => ℝ × ℝ) 0).symm (x, y) ∈ s} = 0) :
    volume s = 0 := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) 0
  have he : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ × ℝ))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (Fin n → ℝ × ℝ))) := by
    simpa only [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume) 0)
  have himage : MeasurableSet (e '' s) := e.measurableSet_image.mpr hs
  calc
    volume s = (Measure.map e volume) (e '' s) := by
      rw [Measure.map_apply e.measurable himage]
      have hpre : e ⁻¹' (e '' s) = s := e.injective.preimage_image s
      rw [hpre]
    _ = ((volume : Measure (ℝ × ℝ)).prod volume) (e '' s) := by rw [he.map_eq]
    _ = 0 := by
      rw [Measure.prod_apply_symm himage]
      apply lintegral_eq_zero_iff' (by
        exact (measurable_measure_prodMk_right himage).aemeasurable) |>.mpr
      filter_upwards [hsec] with y hy
      have h_eq : (fun x : ℝ × ℝ => (x, y)) ⁻¹' (e '' s) =
          {x : ℝ × ℝ | e.symm (x, y) ∈ s} := by
        ext x
        constructor
        · rintro ⟨z, hz, hzy⟩
          have hzs : z = e.symm (x, y) := by
            simpa using congrArg e.symm hzy
          simpa [hzs] using hz
        · intro hy'
          exact ⟨e.symm (x, y), hy', e.apply_symm_apply (x, y)⟩
      simp only [Pi.zero_apply]
      rw [h_eq]
      exact hy

/-- A measurable subset of the plane with countable vertical sections is null. -/
theorem w8_measure_zero_of_countable_vertical_sections (s : Set (ℝ × ℝ))
    (hs : MeasurableSet s)
    (hsec : ∀ a : ℝ, ({b : ℝ | (a, b) ∈ s}).Countable) : volume s = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply Measure.measure_prod_null_of_ae_null hs
  filter_upwards with a
  change volume {b : ℝ | (a, b) ∈ s} = 0
  exact (hsec a).measure_zero volume

/-- The bad set for a new point added to the tuple `y`. -/
def w8Slice (g : L2R) {n : ℕ} (y : Fin n → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | tfShift x g ∈ Submodule.span ℂ (Set.range fun i => tfShift (y i) g)}

theorem w8_isClosed_slice (g : L2R) {n : ℕ} (y : Fin n → ℝ × ℝ) :
    IsClosed (w8Slice g y) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => tfShift (y i) g)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  exact (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_tfShift_apply g)

theorem w8_slice_vertical_finite (g : L2R) (hg : g ≠ 0) {n : ℕ} (y : Fin n → ℝ × ℝ)
    (a : ℝ) : ({b : ℝ | (a, b) ∈ w8Slice g y}).Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
  have hli := linearIndependent_tfShift_vertical s a g hg
  let W : Submodule ℂ L2R := Submodule.span ℂ (Set.range fun i => tfShift (y i) g)
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hmem : ∀ b : ↥s, tfShift (a, (b : ℝ)) g ∈ W := fun b => hsub b.2
  let f : ↥s → W := fun b => ⟨tfShift (a, (b : ℝ)) g, hmem b⟩
  have hf : LinearIndependent ℂ f := LinearIndependent.of_comp W.subtype hli
  have hle := hf.fintype_card_le_finrank
  have hW : Module.finrank ℂ W ≤ n := by
    calc Module.finrank ℂ W ≤ Fintype.card (Fin n) := finrank_range_le_card _
      _ = n := Fintype.card_fin n
  simp only [Fintype.card_coe] at hle
  omega

theorem w8_slice_null (g : L2R) (hg : g ≠ 0) {n : ℕ} (y : Fin n → ℝ × ℝ) :
    volume (w8Slice g y) = 0 :=
  w8_measure_zero_of_countable_vertical_sections _ (w8_isClosed_slice g y).measurableSet
    fun a => (w8_slice_vertical_finite g hg y a).countable

theorem w8_ae_step (g : L2R) (hg : g ≠ 0) (n : ℕ)
    (h : ∀ᵐ y : Fin n → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (y i) g)) :
    ∀ᵐ μ : Fin (n + 1) → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (μ i) g) := by
  have hs := w8_measurableSet_dependenceSet (n + 1) g
  have : volume (w8DependenceSet (n + 1) g) = 0 := by
    apply w8_measure_zero_pi_of_sections _ hs
    filter_upwards [h] with y hy
    refine measure_mono_null ?_ (w8_slice_null g hg y)
    intro x hx
    change ¬ LinearIndependent ℂ _ at hx
    have hc : (fun i => tfShift ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 1) => ℝ × ℝ) 0).symm (x, y) i) g) =
        Fin.cons (tfShift x g) (fun i => tfShift (y i) g) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hc, linearIndependent_finCons] at hx
    by_contra hxs
    exact hx ⟨hy, hxs⟩
  exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun μ hμ => by simpa [w8DependenceSet] using hμ

theorem thmC_ae_linearIndependent_of_measure_zero
    (hC2 : ∀ (g : L2R), g ≠ 0 → ∀ (Λ₃ : Finset (ℝ × ℝ)), Λ₃.card = 3 →
      volume (extensionFailureSet g Λ₃) = 0)
    (g : L2R) (hg : g ≠ 0) :
    ∀ᵐ μ : Fin 4 → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (μ i) g) := by
  have h0 : ∀ᵐ y : Fin 0 → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (y i) g) :=
    Filter.Eventually.of_forall fun y => linearIndependent_empty_type
  exact w8_ae_step g hg 3 (w8_ae_step g hg 2 (w8_ae_step g hg 1 (w8_ae_step g hg 0 h0)))

end HRTSym

end

end
