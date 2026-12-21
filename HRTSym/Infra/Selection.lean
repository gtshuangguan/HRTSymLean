module

public import Mathlib
public import HRTSym.Frozen.Defs.L2R

/-! Selection lemmas for measurable sets and null sets. -/

public section

namespace HRTSym

open MeasureTheory

private def w6Tail (S : Set ℝ) (A : ℕ → Set ℝ) (I : Set ℕ) (m : ℕ) : Set ℝ :=
  S ∩ ⋃ n, {x : ℝ | n ∈ I ∧ m ≤ n ∧ x ∈ A n}

theorem w6_reverse_fatou_selection
    (S : Set ℝ) (A : ℕ → Set ℝ) (I : Set ℕ) (c : ENNReal)
    (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤)
    (hA : ∀ n, MeasurableSet (A n)) (hI : I.Infinite)
    (hc : 0 < c)
    (hmeasure : ∀ n ∈ I, c ≤ volume (S ∩ A n)) :
    ∃ t ∈ S, ∀ m, ∃ n ∈ I, m ≤ n ∧ t ∈ A n := by
  let T : ℕ → Set ℝ := w6Tail S A I
  have hTmeas : ∀ m, MeasurableSet (T m) := by
    classical
    intro m
    dsimp [T, w6Tail]
    exact hS.inter (MeasurableSet.iUnion fun n => by
      by_cases hnI : n ∈ I
      · by_cases hmn : m ≤ n
        · simpa [hnI, hmn] using hA n
        · simp [hnI, hmn]
      · simp [hnI])
  have hTanti : Antitone T := by
    intro m k hmk x hx
    rcases hx with ⟨hxS, hxTail⟩
    change x ∈ ⋃ n, {x : ℝ | n ∈ I ∧ k ≤ n ∧ x ∈ A n} at hxTail
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxTail
    rcases hn with ⟨hnI, hmn, hxA⟩
    refine ⟨hxS, Set.mem_iUnion_of_mem n ?_⟩
    exact ⟨hnI, le_trans hmk hmn, hxA⟩
  have hTlower : ∀ m, c ≤ volume (T m) := by
    intro m
    obtain ⟨n, hnI, hmn⟩ := hI.exists_gt m
    apply le_trans (hmeasure n hnI)
    apply measure_mono
    intro x hx
    exact ⟨hx.1, Set.mem_iUnion_of_mem n
      (show x ∈ {x : ℝ | n ∈ I ∧ m ≤ n ∧ x ∈ A n} from ⟨hnI, hmn.le, hx.2⟩)⟩
  have hTfin : ∃ m, volume (T m) ≠ ⊤ := by
    refine ⟨0, ne_top_of_le_ne_top hSfin ?_⟩
    exact measure_mono (by
      intro x hx
      exact hx.1)
  have hlimit : volume (⋂ m, T m) = ⨅ m, volume (T m) :=
    hTanti.measure_iInter (fun m => (hTmeas m).nullMeasurableSet) hTfin
  have hpos : 0 < volume (⋂ m, T m) := by
    rw [hlimit]
    exact lt_of_lt_of_le hc (le_iInf hTlower)
  have hnonempty : (⋂ m, T m).Nonempty := by
    by_contra hempty
    have heq : (⋂ m, T m) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    rw [heq, measure_empty] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨t, ht⟩ := hnonempty
  refine ⟨t, ?_, ?_⟩
  · exact (Set.mem_iInter.mp ht) 0 |>.1
  · intro m
    have htm := (Set.mem_iInter.mp ht) m
    have htm' : t ∈ S ∩ ⋃ n, {x : ℝ | n ∈ I ∧ m ≤ n ∧ x ∈ A n} := by
      simpa [T, w6Tail] using htm
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htm'.2
    exact ⟨n, hn.1, hn.2.1, hn.2.2⟩

theorem w6_reverse_fatou_residue_selection
    (S : Set ℝ) (A : ℕ → Set ℝ) (I : Set ℕ) (N : ℕ → ℕ)
    (q : ℕ) (hq : 0 < q) (c : ENNReal)
    (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤)
    (hA : ∀ n, MeasurableSet (A n)) (hI : I.Infinite)
    (hc : 0 < c)
    (hmeasure : ∀ n ∈ I, c ≤ volume (S ∩ A n)) :
    ∃ t ∈ S, ∃ r < q, {n | n ∈ I ∧ t ∈ A n ∧ N n % q = r}.Infinite := by
  obtain ⟨t, htS, ht⟩ := w6_reverse_fatou_selection S A I c hS hSfin hA hI hc hmeasure
  let C : Set ℕ := {n | n ∈ I ∧ t ∈ A n}
  have hC : C.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro m
    obtain ⟨n, hnI, hmn, htn⟩ := ht (m + 1)
    exact ⟨n, ⟨hnI, htn⟩, by omega⟩
  let fiber : ℕ → Set ℕ := fun r => {n | n ∈ C ∧ N n % q = r}
  have hcover : C ⊆ ⋃ r ∈ Finset.range q, fiber r := by
    intro n hn
    refine Set.mem_iUnion.2 ⟨N n % q, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    · exact ⟨hn, rfl⟩
  have hex : ∃ r ∈ Finset.range q, (fiber r).Infinite := by
    by_contra hnone
    have hfinite : ∀ r ∈ Finset.range q, (fiber r).Finite := by
      intro r hr
      exact Set.not_infinite.mp (fun h => hnone ⟨r, hr, h⟩)
    have hunion : (⋃ r ∈ (Finset.range q : Set ℕ), fiber r).Finite := by
      exact (Finset.range q).finite_toSet.biUnion fun r hr =>
        hfinite r hr
    exact hC (hunion.subset hcover)
  obtain ⟨r, hr, hrf⟩ := hex
  refine ⟨t, htS, r, (Finset.mem_range.mp hr), ?_⟩
  simpa [fiber, C, and_assoc] using hrf

theorem w6_zInteger_saturation_null (N : Set ℝ) (hN : volume N = 0) :
    volume (⋃ n : ℤ, {x : ℝ | x - (n : ℝ) ∈ N}) = 0 := by
  apply measure_iUnion_null
  intro n
  rw [show {x : ℝ | x - (n : ℝ) ∈ N} = (fun x : ℝ => -(n : ℝ) + x) ⁻¹' N by
    ext x
    change x - (n : ℝ) ∈ N ↔ -(n : ℝ) + x ∈ N
    have hx : x - (n : ℝ) = -(n : ℝ) + x := by ring
    rw [hx]]
  rw [measure_preimage_add]
  exact hN

theorem w6_nonzero_l2_can_vanish_on_unit_interval :
    ∃ g : L2R, g ≠ 0 ∧
      ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → g t = 0 := by
  let g : L2R := MeasureTheory.indicatorConstLp (p := (2 : ENNReal))
    (s := Set.Icc (2 : ℝ) 3) measurableSet_Icc (by finiteness) (1 : ℂ)
  have hgNorm : ‖g‖ = ‖(1 : ℂ)‖ * (volume.real (Set.Icc (2 : ℝ) 3)) ^
      (1 / (2 : ENNReal).toReal) := by
    dsimp [g]
    exact MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)
  have hgpos : 0 < ‖g‖ := by
    rw [hgNorm]
    norm_num [Measure.real, Real.volume_Icc]
  refine ⟨g, (norm_pos_iff.mp hgpos), ?_⟩
  have hrepr : (g : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (2 : ℝ) 3).indicator (fun _ => (1 : ℂ)) := by
    dsimp [g]
    exact MeasureTheory.indicatorConstLp_coeFn
  filter_upwards [hrepr] with t ht
  intro hunit
  have hout : t ∉ Set.Icc (2 : ℝ) 3 := by
    simp only [Set.mem_Icc] at hunit ⊢
    rintro ⟨h2, h3⟩
    linarith
  rw [ht, Set.indicator_of_notMem hout]

end HRTSym

end
