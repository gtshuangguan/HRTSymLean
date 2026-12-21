# Final checks, 2026-12-21

## ABI (scripts/compute_abi.py)
```
HRTSym.L2R 42298fedc30d9d727fd70ca8d65da24e0c1f14406601314fe15c5315af369adc
HRTSym.e 5b12ff20e5fab5e5f07a9d702ccda2ace4ed4ac9a2be5bd0288f3aec56f48d9f
HRTSym.translation f38163f4bd8101935690a1fa4da53120fdc2a9e7e69e69356eadaa2104c3a523
HRTSym.modulation 37cf32ab04ef91f325c2888b24dc29c4b55e43a7aec25f4e499dea4915ae2caf
HRTSym.tfShift 7e880080a72aa8c64be9363614d031692cb9bebaa80f616c86cfad2f6bfd5d0c
HRTSym.extensionFailureSet a9cc216133f76b363e45ea5f7bff18c6ed820c492129703c6e825341e32eb83c
HRTSym.distInt 9c6af635ba46c7c3dd38dadf8d296cc135748bf7aa560615f29638333b146690
HRTSym.BesicovitchCompactSubsets 57d968860fabe1008d2c72342adec04b70f4bae48b7bcf6ebca915624100c353
HRTSym.MarstrandSlicing 57d968860fabe1008d2c72342adec04b70f4bae48b7bcf6ebca915624100c353
HRTSym.thmA 535e2372ac76356d15e062f7605f39e6215a44657d422ebb12fddd33a2b8d208
HRTSym.thm31 ec1a2be106f1eeef6c371be403a03b2623dcd8a2e55e226e8be65b6fd28d544f
HRTSym.corB 03ff5672e5f87533fea8f4c3f151ed3bb46d42cde83879a297fef52c59b9c5d0
HRTSym.corCounterexampleConfig 477709d2327098b465863de0aa9b5b94761becb6690440b07182b7644f1a0beb
HRTSym.thmC_isCompact 463c31358fa76fceaf78a6a9d741b2ca392ffd2789576dc6ff61cda21be9d188
HRTSym.thmC_measure_zero 20e7f65779b56f5f8c8d5bb1176c1d1cbd818f97259c96b634fd7f27b5ae1a36
HRTSym.thmC_dimH_le_one_of_marstrand 993a36ae1a3b28d9cefa6a939a2fc9076a47a2931d8c7895a5942bc02205523d
HRTSym.thmC_totallyDisconnected 8d08cf005a19f72242668979d9ab274a2176f3e94e7e7015c45ccb092f00ff80
HRTSym.thmC_ae_linearIndependent 8e571c10d011cda0a63f1e984967d90145a676a6b431311b9bfbfab6383d0bc5
HRTSym.dz_prop21 18072f5fe33b6d09488e38776bf9aa8dd33dd8662ac3fb673b61673cfb9e56a6
HRTSym.lemma41 bb61d429a09f9f20b341930ced564297f0c98631bb254bcc4c402211d425ea21
```
20/20 match manifest abi_sha256.

## Trust base (scripts/check_trust_base.py --replay)
```
token scan: 88 files, OK
roots: 20; constants reached: 66766; supplying modules outside core and Mathlib: 85 (written to /home/user/hrtsymlean/.lake/trust-base-modules.txt)
axioms reached: [Quot.sound, Classical.choice, propext]
TRUST-BASE WALK OK
TRUST-BASE CHECK OK
replay: 85/85 modules pass (lake env leanchecker, 3 in parallel)
```

## Graph
Route nodes for R-2..R-7 (R-1 = existing thm:32#route-thmA), printed-proof routes for each owner, AMEND records by graph-writer-5, independently reviewed by graph-review-6 (two rounds, graph-review-6.md). LEAN_* fields filled for all nodes. Gate --require-complete-coverage --require-all-reachable --check rc=0. --require-reviewed fails only on ext:okoudjou2019.thm6 (DISPUTED since the original review), reached only through the unused Section 3 alternative route thm:32#route-sec3.

## Rerun after cleanup (c67f6f7)
ABI 20/20; trust-base walk OK (66,598 constants, standard axioms only); leanchecker replay 85/85 modules pass; graph gate rc=0; all 118 graph LEAN_REF names exist.
