# Findings ledger (candidate source errors and watch items)

Each item must be checked against the pinned PDF by its writer and then by an independent refute-first verifier.

| ID | Location | Quote / issue | Status |
|---|---|---|---|
| W-1 | L847-L850 | Theorem 3.1 assumes Λ₀ but concludes about 𝒢(g, Λ) (the normalized set). Freeze the Λ₀ reading. | CANDIDATE |
| W-2 | L501-L503 vs DZ (4) | Separation hypothesis min{⟨x⟩/N, …} ≥ δ/N; compare with DZ's own wording (PDF image). | RESOLVED: matches DZ p.153 (4) exactly (review-2) |
| W-3 | L572-L582 | Lemma 2.4 does not state 𝒫(N) is measurable, but §3.2 applies reverse Fatou to it. | CANDIDATE (frozen Lemma 4.1 includes measurability) |
| W-4 | L979-L983 | Case (3) assumes b ∉ ℚ but never uses it (basis of R-2). | NOTE |
| W-5 | L333 | "V has dimension three" needs three-point HRT; Theorem C needs only dim V ≤ 3. | NOTE |
| W-6 | L475-L497 vs DZ p.152-153 | DZ fix 0 < α < 1 and state Prop 2.1 for odd k; the paper applies it to any irrational a > 0 via the parity remark (L509-L547). The reduction from a to {a} must be checked. | PLANNED: derived theorem dz_prop21_all via fract reduction and β = 1 − θ reflection (review-2 F1) |
