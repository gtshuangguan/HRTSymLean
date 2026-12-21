module

public import Mathlib
public import HRTSym.Infra.DZ.CutoffPair

public section
noncomputable section
namespace HRTSym

/-- Enumerate a residue class from its first point above an integer cutoff. -/
lemma dz_residue_enumeration (L P M r a : ℤ) (hM : 0 < M)
    (ha : L ≤ a) (ha' : a < L + M) (har : a % M = r % M) :
    ∃ T : ℕ, (∀ i < T, (a : ℝ) + i * M ≤ P) ∧
      (P : ℝ) < a + T * M ∧
      ∀ f : ℤ → ℝ,
        (∑ j ∈ (Finset.Icc L P).filter (fun j => j % M = r % M), f j) =
        ∑ i ∈ Finset.range T, f (a + M * (i : ℤ)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨n, hn⟩ := exists_nat_gt (((P : ℝ) - a) / M)
  have hex : ∃ n : ℕ, (P : ℝ) < a + n * M := by
    refine ⟨n, ?_⟩
    have := (div_lt_iff₀ hMr).mp hn
    linarith
  let T := Nat.find hex
  have hnxt : (P : ℝ) < a + T * M := Nat.find_spec hex
  have hpre : ∀ i < T, (a : ℝ) + i * M ≤ P := by
    intro i hi
    exact le_of_not_gt (Nat.find_min hex hi)
  refine ⟨T, hpre, hnxt, ?_⟩
  intro f
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => a + M * (i : ℤ))
  · intro i hi
    have hip := hpre i (Finset.mem_range.mp hi)
    have hi0 : (0 : ℤ) ≤ i := by positivity
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · nlinarith
      · exact_mod_cast (show (a : ℝ) + (M : ℝ) * i ≤ P by nlinarith)
    · simpa [Int.add_emod] using har
  · intro i hi j hj he
    have he' : (i : ℤ) = j := by nlinarith
    exact_mod_cast he'
  · intro j hj
    obtain ⟨hjLP, hjr⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjL, hjP⟩ := Finset.mem_Icc.mp hjLP
    have ham : a ≡ j [ZMOD M] := har.trans hjr.symm
    obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp ham
    have hq0 : 0 ≤ q := by
      by_contra h
      have : q ≤ -1 := by omega
      have : M * q ≤ -M := by nlinarith
      omega
    have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have hjrepr : a + M * (q.toNat : ℤ) = j := by rw [hqcast]; omega
    have hiT : q.toNat < T := by
      by_contra h
      have ht : T ≤ q.toNat := by omega
      have htr : (T : ℝ) ≤ q.toNat := by exact_mod_cast ht
      have hjreal : (a : ℝ) + (M : ℝ) * q.toNat ≤ P := by
        exact_mod_cast (show a + M * (q.toNat : ℤ) ≤ P by omega)
      nlinarith
    exact ⟨q.toNat, Finset.mem_range.mpr hiT, hjrepr⟩
  · intro i hi
    rfl

/-- Opposite positive residue classes encode both signs in a symmetric
integer annulus. Their signed reciprocal sum has no logarithmic loss. -/
theorem dz_opposite_residue_annulus (L P M r : ℤ) (hL : 0 < L) (hM : 0 < M) :
    |(∑ j ∈ (Finset.Icc L P).filter (fun j => j % M = r % M), (j : ℝ)⁻¹) -
      ∑ j ∈ (Finset.Icc L P).filter (fun j => j % M = (-r) % M), (j : ℝ)⁻¹| ≤
        2 / (L : ℝ) := by
  let a := L + (r - L) % M
  let b := L + (-r - L) % M
  have hm0 : M ≠ 0 := ne_of_gt hM
  have ha : L ≤ a := by
    dsimp [a]
    have := Int.emod_nonneg (r - L) hm0
    omega
  have hb : L ≤ b := by
    dsimp [b]
    have := Int.emod_nonneg (-r - L) hm0
    omega
  have ha' : a < L + M := by
    dsimp [a]
    have := Int.emod_lt_of_pos (r - L) hM
    omega
  have hb' : b < L + M := by
    dsimp [b]
    have := Int.emod_lt_of_pos (-r - L) hM
    omega
  have har : a % M = r % M := by
    have h := (Int.mod_modEq (r - L) M).add_left L
    simpa only [Int.ModEq, a, add_sub_cancel] using h
  have hbr : b % M = (-r) % M := by
    have h := (Int.mod_modEq (-r - L) M).add_left L
    simpa only [Int.ModEq, b, add_sub_cancel] using h
  obtain ⟨T, hT, hTnext, hTeq⟩ := dz_residue_enumeration L P M r a hM ha ha' har
  obtain ⟨U, hU, hUnext, hUeq⟩ := dz_residue_enumeration L P M (-r) b hM hb hb' hbr
  rw [hTeq, hUeq]
  push_cast
  have hab : |(a : ℝ) - b| ≤ M := by
    apply abs_le.mpr
    constructor
    · exact_mod_cast (show -M ≤ a - b by omega)
    · exact_mod_cast (show a - b ≤ M by omega)
  have h := dz_progression_annulus (L : ℝ) a b M P T U
    (by exact_mod_cast hL) (by exact_mod_cast hM.le)
    (by exact_mod_cast ha) (by exact_mod_cast hb) hab hT hU hTnext hUnext
  simpa [mul_comm] using h

/-- The signed harmonic estimate for a single residue class on an arbitrary
symmetric integer annulus. Pairing the signs closes the printed proof's
harmonic-divergence gap, uniformly in the upper endpoint. -/
theorem dz_residue_harmonic (L P M r : ℤ) (hL : 0 < L) (hP : 0 ≤ P)
    (hM : 0 < M) :
    |∑ j ∈ (Finset.Icc (-P) P).filter
        (fun j => L ≤ |j| ∧ j % M = r % M), (j : ℝ)⁻¹| ≤ 2 / (L : ℝ) := by
  classical
  let s := (Finset.Icc (-P) P).filter
    (fun j => L ≤ |j| ∧ j % M = r % M)
  have hpos : s.filter (fun j => 0 ≤ j) =
      (Finset.Icc L P).filter (fun j => j % M = r % M) := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj, hdist, hmod⟩, hsign⟩
      rw [abs_of_nonneg hsign] at hdist
      exact ⟨⟨hdist, hj.2⟩, hmod⟩
    · rintro ⟨hj, hmod⟩
      have hj0 : 0 ≤ j := by omega
      rw [abs_of_nonneg hj0]
      exact ⟨⟨⟨by omega, hj.2⟩, hj.1, hmod⟩, hj0⟩
  have hnegmod (j : ℤ) : (-j) % M = r % M ↔ j % M = (-r) % M := by
    simpa only [Int.ModEq, neg_neg] using
      (Int.neg_modEq_neg (n := M) (a := j) (b := -r))
  have hneg : (∑ j ∈ s.filter (fun j => ¬0 ≤ j), (j : ℝ)⁻¹) =
      -(∑ j ∈ (Finset.Icc L P).filter
        (fun j => j % M = (-r) % M), (j : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    symm
    apply Finset.sum_bij (fun (j : ℤ) _ => -j)
    · intro j hj
      obtain ⟨hjLP, hjmod⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjL, hjP⟩ := Finset.mem_Icc.mp hjLP
      have hj0 : 0 ≤ j := by omega
      apply Finset.mem_filter.mpr
      refine ⟨?_, by omega⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, (hnegmod j).mpr hjmod⟩
      simpa [abs_of_nonneg hj0] using hjL
    · intro j hj k hk he
      omega
    · intro j hj
      obtain ⟨hj, hsign⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjp, hdist, hmod⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hjp
      have hj0 : j ≤ 0 := by omega
      refine ⟨-j, ?_, by omega⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_, by omega⟩, ?_⟩
      · simpa [abs_of_nonpos hj0] using hdist
      · exact (hnegmod (-j)).mp (by simpa only [neg_neg] using hmod)
    · intro j hj
      simp
  have he := Finset.sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)
    (fun j => (j : ℝ)⁻¹)
  rw [hpos, hneg] at he
  change |∑ j ∈ s, (j : ℝ)⁻¹| ≤ _
  rw [← he, ← sub_eq_add_neg]
  exact dz_opposite_residue_annulus L P M r hL hM

end HRTSym
end
end
