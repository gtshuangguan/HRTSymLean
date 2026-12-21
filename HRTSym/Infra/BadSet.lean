module

public import Mathlib
public import HRTSym.Frozen.Defs.DistInt

public section

noncomputable section

open MeasureTheory Set

namespace HRTSym

/-- The exceptional set in the proof of the circle-root product estimate. -/
def w5BadSet (δ : ℝ) (N : ℕ) (a : ℝ) : Set ℝ :=
  {u | u ∈ Icc 0 1 ∧ (
    distInt u / (N : ℝ) < δ / (N : ℝ) ∨
    ∃ m ∈ Finset.Icc 1 N,
      distInt (u - (m : ℝ) * a) < δ / (N : ℝ) ∨
      distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ))}

theorem w5_measurable_distInt : Measurable (distInt : ℝ → ℝ) := by
  change Measurable (fun x : ℝ => |x - (round x : ℝ)|)
  have hfloor : Measurable (fun x : ℝ => ⌊x + 1 / 2⌋) :=
    Int.measurable_floor.comp (measurable_id.add_const (1 / 2 : ℝ))
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hround : Measurable (fun x : ℝ => (round x : ℝ)) := by
    convert hcast.comp hfloor using 1
    funext x
    simp [round_eq]
  exact measurable_abs.comp (measurable_id.sub hround)

theorem w5_measurable_badSet (δ a : ℝ) (N : ℕ) : MeasurableSet (w5BadSet δ N a) := by
  change MeasurableSet (Icc (0 : ℝ) 1 ∩ {u |
    distInt u / (N : ℝ) < δ / (N : ℝ) ∨
    ∃ m ∈ Finset.Icc 1 N,
      distInt (u - (m : ℝ) * a) < δ / (N : ℝ) ∨
      distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ)})
  have hma (m : ℕ) : Measurable (fun u : ℝ => distInt (u - (m : ℝ) * a)) :=
    w5_measurable_distInt.comp (measurable_id.sub measurable_const)
  have hmn (m : ℕ) : Measurable (fun u : ℝ => distInt (u - (m : ℝ) / (N : ℝ))) :=
    w5_measurable_distInt.comp (measurable_id.sub measurable_const)
  have hfirst : MeasurableSet {u : ℝ | distInt u / (N : ℝ) < δ / (N : ℝ)} :=
    (w5_measurable_distInt.div_const _ measurableSet_Iio)
  refine measurableSet_Icc.inter ?_
  have hbi : MeasurableSet (⋃ m ∈ Finset.Icc 1 N,
      {u | distInt (u - (m : ℝ) * a) < δ / (N : ℝ) ∨
        distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ)}) := by
    refine Finset.measurableSet_biUnion _ fun m hm => ?_
    exact (hma m measurableSet_Iio).union (hmn m measurableSet_Iio)
  convert hfirst.union hbi using 1 <;> ext u <;> simp

theorem w5_measure_distInt_window (x r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    volume {u : ℝ | u ∈ Icc 0 1 ∧ distInt (u - x) < r} ≤ ENNReal.ofReal (2 * r) := by
  let c := Int.fract x
  have hc0 : 0 ≤ c := Int.fract_nonneg x
  have hc1 : c < 1 := Int.fract_lt_one x
  have hfrac (u : ℝ) : Int.fract (u - x) = Int.fract (u - c) := by
    dsimp [c]
    exact (Int.fract_sub_fract u x).symm
  let A := Icc c (min 1 (c + r)) ∪ Icc 0 (max 0 (c + r - 1))
  let B := Icc (min 1 (max 0 (c + 1 - r))) 1 ∪ Icc (max 0 (c - r)) c
  have hsub : {u : ℝ | u ∈ Icc 0 1 ∧ distInt (u - x) < r} ⊆ A ∪ B := by
    rintro u ⟨hu, hd⟩
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hd' : min (Int.fract (u - c)) (1 - Int.fract (u - c)) < r := by
      simpa [distInt, abs_sub_round_eq_min, hfrac] using hd
    by_cases hcu : c ≤ u
    · have hle : u - c ≤ 1 := by linarith [hc0, hu1]
      by_cases heq : u - c = 1
      · right
        left
        refine ⟨(min_le_right _ _).trans (max_le hu0 (by linarith)), hu1⟩
      · have hf : Int.fract (u - c) = u - c :=
          Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hcu,
            lt_of_le_of_ne hle (fun h => heq h)⟩
        rw [hf] at hd'
        rcases min_lt_iff.mp hd' with hlo | hhi
        · left
          left
          refine ⟨hcu, le_min hu1 ?_⟩
          linarith
        · right
          left
          refine ⟨(min_le_right _ _).trans (max_le hu0 (by linarith)), hu1⟩
    · have huc : u < c := lt_of_not_ge hcu
      have hf : Int.fract (u - c) = u - c + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith [hc0], ?_⟩
        exact ⟨-1, by ring⟩
      rw [hf] at hd'
      rcases min_lt_iff.mp hd' with hlo | hhi
      · left
        right
        have hupper : u ≤ c + r - 1 := by linarith
        exact ⟨hu0, hupper.trans (le_max_right 0 (c + r - 1))⟩
      · right
        right
        refine ⟨max_le hu0 (by linarith), huc.le⟩
  have hA : volume A ≤ ENNReal.ofReal r := by
    dsimp [A]
    calc
      volume (Icc c (min 1 (c + r)) ∪ Icc 0 (max 0 (c + r - 1)))
          ≤ volume (Icc c (min 1 (c + r))) + volume (Icc 0 (max 0 (c + r - 1))) :=
            measure_union_le _ _
      _ = ENNReal.ofReal (min 1 (c + r) - c) + ENNReal.ofReal (max 0 (c + r - 1)) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            simp only [sub_zero]
      _ = ENNReal.ofReal (min 1 (c + r) - c + max 0 (c + r - 1)) := by
            rw [ENNReal.ofReal_add (sub_nonneg.mpr (le_min hc1.le (by linarith)))
              (le_max_left _ _)]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
            by_cases h : c + r ≤ 1
            · rw [min_eq_right h, max_eq_left (by linarith)]
              linarith
            · have h' : 1 ≤ c + r := le_of_not_ge h
              rw [min_eq_left h', max_eq_right (by linarith)]
              linarith)
  have hB : volume B ≤ ENNReal.ofReal r := by
    dsimp [B]
    calc
      volume (Icc (min 1 (max 0 (c + 1 - r))) 1 ∪ Icc (max 0 (c - r)) c)
          ≤ volume (Icc (min 1 (max 0 (c + 1 - r))) 1) + volume (Icc (max 0 (c - r)) c) :=
            measure_union_le _ _
      _ = ENNReal.ofReal (1 - min 1 (max 0 (c + 1 - r))) +
          ENNReal.ofReal (c - max 0 (c - r)) := by
            rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal (1 - min 1 (max 0 (c + 1 - r)) + (c - max 0 (c - r))) := by
            rw [ENNReal.ofReal_add
              (sub_nonneg.mpr (min_le_left _ _))
              (sub_nonneg.mpr (max_le_iff.mpr ⟨hc0, by linarith⟩))]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
            by_cases h : c ≤ r
            · have hl : max 0 (c + 1 - r) ≤ 1 :=
                max_le_iff.mpr ⟨by norm_num, by linarith⟩
              rw [min_eq_right hl]
              rw [max_eq_right (show 0 ≤ c + 1 - r by linarith)]
              rw [max_eq_left (show c - r ≤ 0 by linarith)]
              linarith
            · have h' : r ≤ c := le_of_not_ge h
              have hl : 1 ≤ max 0 (c + 1 - r) :=
                le_trans (by linarith : 1 ≤ c + 1 - r) (le_max_right _ _)
              rw [min_eq_left hl]
              rw [max_eq_right (show 0 ≤ c - r by linarith)]
              linarith)
  calc
    volume {u : ℝ | u ∈ Icc 0 1 ∧ distInt (u - x) < r}
        ≤ volume (A ∪ B) := measure_mono hsub
    _ ≤ volume A + volume B := measure_union_le _ _
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hA hB
    _ = ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_add hr.le hr.le]
      congr 1
      ring

theorem w5_measure_badSet (δ a : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hN : 1 ≤ N) :
    volume (w5BadSet δ N a) ≤ ENNReal.ofReal (6 * δ) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hr : 0 < δ / (N : ℝ) := div_pos hδ hNpos
  have hr' : δ / (N : ℝ) < 1 / 2 := by
    calc
      δ / (N : ℝ) ≤ δ := div_le_self hδ.le (by exact_mod_cast hN)
      _ < 1 / 2 := hδ'
  let S₀ : Set ℝ := {u | u ∈ Icc 0 1 ∧ distInt u / (N : ℝ) < δ / (N : ℝ)}
  let Sm : ℕ → Set ℝ := fun m =>
    {u | u ∈ Icc 0 1 ∧
      (distInt (u - (m : ℝ) * a) < δ / (N : ℝ) ∨
        distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ))}
  have hdecomp : w5BadSet δ N a = S₀ ∪ ⋃ m ∈ Finset.Icc 1 N, Sm m := by
    ext u
    simp only [w5BadSet, S₀, Sm, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_union,
      Set.mem_iUnion]
    constructor
    · rintro ⟨hI, hfirst | ⟨m, hm, hA | hB⟩⟩
      · exact Or.inl ⟨hI, hfirst⟩
      · exact Or.inr ⟨m, hm, hI, Or.inl hA⟩
      · exact Or.inr ⟨m, hm, hI, Or.inr hB⟩
    · rintro (⟨hI, hfirst⟩ | ⟨m, hm, hI, hA | hB⟩)
      · exact ⟨hI, Or.inl hfirst⟩
      · exact ⟨hI, Or.inr ⟨m, hm, Or.inl hA⟩⟩
      · exact ⟨hI, Or.inr ⟨m, hm, Or.inr hB⟩⟩
  have hfirst : volume S₀ ≤ ENNReal.ofReal (2 * δ) := by
    calc
      volume S₀ ≤ volume {u : ℝ | u ∈ Icc 0 1 ∧ distInt u < δ} := by
        apply measure_mono
        intro u hu
        refine ⟨hu.1, ?_⟩
        exact (mul_lt_mul_iff_of_pos_right hNpos).mp
          ((div_lt_div_iff₀ hNpos hNpos).mp hu.2)
      _ ≤ ENNReal.ofReal (2 * δ) := by
        simpa only [sub_zero] using w5_measure_distInt_window 0 δ hδ hδ'
  have hpiece (m : ℕ) : volume (Sm m) ≤ ENNReal.ofReal (4 * (δ / (N : ℝ))) := by
    let S₁ : Set ℝ := {u | u ∈ Icc 0 1 ∧
      distInt (u - (m : ℝ) * a) < δ / (N : ℝ)}
    let S₂ : Set ℝ := {u | u ∈ Icc 0 1 ∧
      distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ)}
    have hsm : Sm m = S₁ ∪ S₂ := by
      ext u
      simp only [Sm, S₁, S₂, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_union]
      tauto
    have h₁ : volume {u : ℝ | u ∈ Icc 0 1 ∧
        distInt (u - (m : ℝ) * a) < δ / (N : ℝ)} ≤
        ENNReal.ofReal (2 * (δ / (N : ℝ))) := by
      exact w5_measure_distInt_window ((m : ℝ) * a) (δ / (N : ℝ)) hr hr'
    have h₂ : volume {u : ℝ | u ∈ Icc 0 1 ∧
        distInt (u - (m : ℝ) / (N : ℝ)) < δ / (N : ℝ)} ≤
        ENNReal.ofReal (2 * (δ / (N : ℝ))) := by
      exact w5_measure_distInt_window ((m : ℝ) / (N : ℝ)) (δ / (N : ℝ)) hr hr'
    calc
      volume (Sm m) = volume (S₁ ∪ S₂) := by rw [hsm]
      _ ≤ volume S₁ + volume S₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * (δ / (N : ℝ))) +
            ENNReal.ofReal (2 * (δ / (N : ℝ))) := add_le_add h₁ h₂
      _ = ENNReal.ofReal (4 * (δ / (N : ℝ))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  have hsum :
      (∑ m ∈ Finset.Icc 1 N, volume (Sm m)) ≤ ENNReal.ofReal (4 * δ) := by
    have hcard : (Finset.Icc 1 N).card = N := by
      simp [Nat.card_Icc, Nat.sub_add_cancel hN]
    calc
      _ ≤ ∑ _m ∈ Finset.Icc 1 N, ENNReal.ofReal (4 * (δ / (N : ℝ))) := by
            apply Finset.sum_le_sum
            intro m hm
            exact hpiece m
      _ = N • ENNReal.ofReal (4 * (δ / (N : ℝ))) := by
            simp [Finset.sum_const, hcard]
      _ = ENNReal.ofReal (4 * δ) := by
            rw [← ENNReal.ofReal_nsmul]
            congr 1
            simp only [nsmul_eq_mul]
            field_simp [ne_of_gt hNpos]
  calc
    volume (w5BadSet δ N a) = volume (S₀ ∪ ⋃ m ∈ Finset.Icc 1 N, Sm m) := by rw [hdecomp]
    _ ≤ volume S₀ + volume (⋃ m ∈ Finset.Icc 1 N, Sm m) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * δ) + ∑ m ∈ Finset.Icc 1 N, volume (Sm m) := by
          exact add_le_add hfirst (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal (4 * δ) := by
          gcongr
    _ = ENNReal.ofReal (6 * δ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end HRTSym

end

end
