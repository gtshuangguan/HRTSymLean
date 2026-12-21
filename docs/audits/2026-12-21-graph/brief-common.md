# Common brief for graph extraction slices (HRTSymLean)

You are a source-graph EXTRACTOR for a Lean verification project. Follow the method in
/tmp/skills/LeanAutoformalizationSkills/skills/build-proof-dependency-graph/SKILL.md (Phases 3-4) and the
"Extraction packet" in .../references/agent-packets.md section 1. Node schema: .../assets/DEPGRAPH.template.md.
Return PACKETS ONLY (node blocks + coverage items); do not edit any repository file.
Do not read any Lean file other than the frozen declaration files listed below (and only their statements);
never read HRTSym/Provider, HRTSym/Infra, proof bodies, or status files.

## Corpus (line-addressable; cite as path#anchor@Lx-Ly)
- P = source/arxiv-2607.26878v2-Revision.tex (sha256 01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2), in /home/user/hrtsymlean.
- DZ = source/demeter-zaharescu-2012-jmaa.extracted.txt (text extraction of the DZ JMAA 2012 PDF; formulas are garbled — check the PDF source/demeter-zaharescu-2012-jmaa.pdf by rendering pages with `python3 -I -c "import pypdfium2 as p; d=p.PdfDocument(PATH); d[i].render(scale=2).to_pil().save(OUT)"` and viewing the PNG when needed). Pages: PDF page index 1 = journal p.152, 2 = p.153, 3 = p.154, 4 = p.155, 5 = p.156.

## Frozen anchors (author-approved; identity only)
| NODE ID | FROZEN_ANCHOR_ID | FROZEN_FILE | FROZEN_DECL | CONTRACT | FROZEN_ABI_SHA256 |
|---|---|---|---|---|---|
| sec1#tfshift | TfShift_v1 | HRTSym/Frozen/Defs/TfShift.lean | HRTSym.tfShift | paper.def.pi v1 | 7e880080a72aa8c64be9363614d031692cb9bebaa80f616c86cfad2f6bfd5d0c |
| def:E | ExtensionFailureSet_v1 | HRTSym/Frozen/Defs/ExtensionFailureSet.lean | HRTSym.extensionFailureSet | paper.def.E v1 | a9cc216133f76b363e45ea5f7bff18c6ed820c492129703c6e825341e32eb83c |
| review:two-lines | ThmA_v1 | HRTSym/Frozen/ThmA.lean | HRTSym.thmA | paper.thmA v1 | 535e2372ac76356d15e062f7605f39e6215a44657d422ebb12fddd33a2b8d208 |
| thm:32 | Thm31_v1 | HRTSym/Frozen/Thm31.lean | HRTSym.thm31 | paper.thm31 v1 | ec1a2be106f1eeef6c371be403a03b2623dcd8a2e55e226e8be65b6fd28d544f |
| review:real | CorB_v1 | HRTSym/Frozen/CorB.lean | HRTSym.corB | paper.corB v1 | 03ff5672e5f87533fea8f4c3f151ed3bb46d42cde83879a297fef52c59b9c5d0 |
| sec1#counterexample-configs | CorCounterexampleConfig_v1 | HRTSym/Frozen/CorCounterexampleConfig.lean | HRTSym.corCounterexampleConfig | paper.cor.counterexampleConfig v1 | 477709d2327098b465863de0aa9b5b94761becb6690440b07182b7644f1a0beb |
| review:extensions.compact | ThmCIsCompact_v1 | HRTSym/Frozen/ThmCIsCompact.lean | HRTSym.thmC_isCompact | paper.thmC.compact v1 | 463c31358fa76fceaf78a6a9d741b2ca392ffd2789576dc6ff61cda21be9d188 |
| review:extensions.null | ThmCMeasureZero_v1 | HRTSym/Frozen/ThmCMeasureZero.lean | HRTSym.thmC_measure_zero | paper.thmC.null v1 | 20e7f65779b56f5f8c8d5bb1176c1d1cbd818f97259c96b634fd7f27b5ae1a36 |
| review:extensions.dimH | ThmCDimH_v1 | HRTSym/Frozen/ThmCDimH.lean | HRTSym.thmC_dimH_le_one_of_marstrand | paper.thmC.dimH v1 | 993a36ae1a3b28d9cefa6a939a2fc9076a47a2931d8c7895a5942bc02205523d |
| review:extensions.totally-disconnected | ThmCTotallyDisconnected_v1 | HRTSym/Frozen/ThmCTotallyDisconnected.lean | HRTSym.thmC_totallyDisconnected | paper.thmC.totallyDisconnected v1 | 8d08cf005a19f72242668979d9ab274a2176f3e94e7e7015c45ccb092f00ff80 |
| review:extensions.ae-independent | ThmCAeLinearIndependent_v1 | HRTSym/Frozen/ThmCAeLinearIndependent.lean | HRTSym.thmC_ae_linearIndependent | paper.thmC.aeIndependent v1 | 8e571c10d011cda0a63f1e984967d90145a676a6b431311b9bfbfab6383d0bc5 |
| dz:prop2.1 | DZProp21_v1 | HRTSym/Frozen/DZProp21.lean | HRTSym.dz_prop21 | dz.prop21 v1 | 18072f5fe33b6d09488e38776bf9aa8dd33dd8662ac3fb673b61673cfb9e56a6 |
| Sec6 | Lemma41_v1 | HRTSym/Frozen/Lemma41.lean | HRTSym.lemma41 | paper.lemma41 v1 | bb61d429a09f9f20b341930ced564297f0c98631bb254bcc4c402211d425ea21 |


Also frozen definitions (not graph nodes unless needed): L2R, e, translation, modulation, distInt, BesicovitchCompactSubsets, MarstrandSlicing (HRTSym/Frozen/Defs/*.lean).

## Conventions (track these)
pi(a,b) = M_b T_a, (a,b) = (time, frequency); g in L^2(R) nonzero; linear independence of a finite Gabor system = LinearIndependent over the Finset subtype; Theorem C split into five independent anchors (ruling S-2); Theorem C.3 is relative to Besicovitch + Marstrand (S-3); DZ Prop 2.1 is formalized from DZ (S-4), stated for odd k and 0<alpha<1; Lemma 4.1 = `Sec6` quantified over all E, D satisfying (3) (D-4); Lemma 2.4 `Sec3` is the n=1 case of Sec6.

## EXTERNAL_POLICY
Cited results are KIND external nodes (ID ext:<bibkey>[.<result>], STATEMENT_SOURCE external:<bibkey>#<result>), LEAN_STATUS EXTERNAL. Standard textbook facts used in one line (Tonelli, Egorov, IVT, compact+Hausdorff bijection is homeomorphism, polynomial factorization over C, analytic zeros) are NOT separate nodes; name them in the consuming step's NOTE. A substantive bridge the source asserts without proof is a step node with NOTE `SOURCE_GAP: ...`.

## Canonical cross-slice IDs (use these exactly when you reference something owned by another slice)
- P §2 (slice A owns): sec2#normalization (dilation to Lambda, L370-L398), sec2#relation (eq:ch3_relation), sec2#good-set (Omega, A, S, eq:L2decay), sec2#cf-setup (convergents, E, D, M_k, N(alpha), L470-L497), prop2.1 (P's citation of DZ Prop 2.1, L501), rem:parity (L509-L547), coro2.3, Sec3, rem:sequence.
- P §3-§4 (slice B owns): thm:32, subsec3.1, subsec3.2, subsec3.3, review:real (proof at L1150-L1202), Sec6, rem:notuniform, lem:vanish, sec4#proof-thmA and its cases sec4#case1..sec4#case4, eq:ch6_relation, review:two-lines.
- P §1 + §5 (slice C owns): sec1#tfshift, sec1#counterexample-configs, def:E, prop:Ebasic (.i compact, .ii dependence, .iii translation), prop:Econstraints (.C1, .C2), review:extensions.compact/.null/.dimH/.totally-disconnected/.ae-independent, ext:besicovitch1952, ext:marstrand1954.
- DZ (slice D owns): dz:prop2.1 and its proof steps dz:prop2.1#<slug>, dz:eq1, dz:eq2, dz:eq3 (existence of E, D), dz:cor2.3 (out of scope: coverage EXCLUDED unless used).
- External citations: ext:linnell1999, ext:heil1996 (collinear / three points), ext:demeter2012 (= DZ main theorem 1.4, (2,2)), ext:demeter2010 (conjugate trick), ext:okoudjou2019.thm6, ext:okoudjou2019.cor2, ext:okoudjou2019.cor4, ext:groc2001.metaplectic, ext:mean-ergodic.

## Output
Write your packet to /tmp/graph/packet-<SLICE>.md: (1) node blocks in exact schema with TOPOLOGY_STATUS: PROPOSED, EXTRACTOR: <your slice tag>, REVIEWER: -, LEAN_STATUS NOT_STARTED/EXTERNAL, LEAN_REF -, LEAN_NOTE -; one EDGE line per DEPS/ROUTES entry, locator = where the TARGET's proof consumes it; (2) coverage ITEM blocks (DEPGRAPH_COVERAGE.template.md schema) for every theorem-like env, definition, labeled/reused display, citation and substantive proof paragraph in your slice, each with a NODE disposition or EXCLUDED + reason; (3) a short list of ambiguities / cross-slice references / suspected source gaps. EDGE rationales must not contain the character `|` except as the two field separators. Do not model the project's planned alternative routes (R-1..R-7); model only what the source proves. Final message: path of the packet and a 5-line summary.
