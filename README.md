# Verified Vuvuzela Metadata-Private Dead-Drop Mix Messaging in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-vuvuzela/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-vuvuzela/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Vuvuzela: Scalable Private Messaging Resistant to Traffic Analysis* by Jelle van den Hooff, David Lazar, Matei Zaharia, and Nickolai Zeldovich (25th ACM Symposium on Operating Systems Principles — SOSP 2015, pp. 137–152), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Vuvuzela** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Symmetric Dead-Drop Swap (`DeadDropRendezvousSwap.lean`)**: Proves that two conversing users deriving identical `dropId` receive each other's payloads (`swap(m_A, m_B) = (m_B, m_A)`) with involutive symmetry `swap(swap(p)) = p`!
- **`1`-of-`3` Mix Chain Bijection (`SingleHonestMixBijection.lean`)**: Proves that composing corrupt permutations around one honest bijection preserves exact bijectivity and maps any input slot to any target output slot under a unique honest shift!
- **Additive Cover-Traffic Masking (`CoverTrafficNoiseAddition.lean`)**: Proves that adding honest dummy pairs `μ + noise ≥ μ` prevents negative/underflow dummy counts and hides whether `realPairs = k` vs `realPairs = k + 1` under matching total `obsCount`!
- **Noiseless Dead-Drop Access-Pattern Leak Counterexample (`VuvuzelaSoundnessExtractor.lean`)**: Exhibits how even with `100%` encrypted onion payloads and an honest mix permutation, observing `size-2` vs `size-1` dead-drop collisions **without** cover noise reveals the exact number of active conversations `C_real` (`2 * C_real + (N - 2 * C_real) = N`, `bins = N - C_real` uniquely pins `C_real = N - bins`!!), proving why Vuvuzela's dummy noise is indispensable!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Symmetric dead-drop mailbox exchange (`Alice puts m_A, gets m_B` and `Bob puts m_B, gets m_A` when sharing `dropId` while unlinked idle users hit distinct drops) | `deadDropSwap_delivers_counterparty_messages`, `deadDropSwap_involutive`, `shared_dh_secret_matches_drop_id`, `idle_single_occupant_receives_dummy`, `reverse_return_onion_restores_plaintext` | [`DeadDropRendezvousSwap.lean`](VerifiedVuvuzela/DeadDropRendezvousSwap.lean) |
| 3-server mix chain composition `π_3 ∘ π_2 ∘ π_1`: a single honest mix server's secret bijection renders end-to-end permutation uniform even if `s - 1` mixes are corrupt | `honest_middle_mix_hits_any_target_slot`, `function_bijective_comp_three_mixes`, `cascade_preserves_batch_cardinality`, `one_of_three_honest_when_two_corrupt`, `all_three_corrupt_leaks_exact_link` | [`SingleHonestMixBijection.lean`](VerifiedVuvuzela/SingleHonestMixBijection.lean) |
| Honest mix dummy-traffic injection `obsCount = realPairs + ∑_{honest} noise_h` masking real conversation count | `cover_traffic_indistinguishable_neighboring_worlds`, `multi_mix_noise_accumulates`, `total_messages_at_exit`, `nonneg_noise_never_reduces_drop_counts`, `concrete_neighbor_ambiguity_example` | [`CoverTrafficNoiseAddition.lean`](VerifiedVuvuzela/CoverTrafficNoiseAddition.lean) |
| Zero-noise exact conversation-count leak (`noise = 0` reveals whether Alice & Bob dialed!) and active malicious-entry drop attack defense | `zero_cover_noise_leaks_exact_conversation_count`, `zero_noise_distinguishes_alice_bob_dialing`, `pre_corrupt_noise_vulnerable_to_drop_tagging`, `privacy_budget_composition_across_rounds` | [`VuvuzelaSoundnessExtractor.lean`](VerifiedVuvuzela/VuvuzelaSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Exact Conversation-Count Leakage From Dead-Drop Histogram Without Dummy Cover Traffic ([`VuvuzelaSoundnessExtractor.lean`](VerifiedVuvuzela/VuvuzelaSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In a dead-drop mixnet of `N` users (`C_real` conversing pairs hitting `C_real` size-2 drops, `N - 2 * C_real` idle users hitting distinct size-1 drops), the exit server observes `numOccupiedDrops = C_real + (N - 2 * C_real) = N - C_real`—without dummy size-2 and size-1 cover traffic, subtracting `N - numOccupiedDrops` leaks `C_real` with probability `1`!
   - **Our Solution**: We prove this exact `N - (N - C_real) = C_real` histogram-inversion leak and prove ambiguity `(C_real, d2 + 1) ↔ (C_real + 1, d2)` once noisy size-2 cover traffic `d2` is added!
2. **Active Malicious First-Mix Dropping Target User's Request ([`CoverTrafficNoiseAddition.lean`](VerifiedVuvuzela/CoverTrafficNoiseAddition.lean))**:
   - **Open Problem During Verification**: If Mix 1 drops Alice's message before the honest mix adds noise, the exit histogram shifts by `-1` on Alice's conversation state!
   - **Our Solution**: We formalize why honest mixes must inject fresh cover noise **after** preceding mix hops so downstream observations include honest noise!

## Scope

This repository mechanizes dead-drop rendezvous involutions, `1`-of-`3` mix permutation hiding, histogram-inversion leakage without cover traffic, and noisy dead-drop indistinguishability of Vuvuzela.

## Axiom Audit

[`VerifiedVuvuzela/Audit/Axioms.lean`](VerifiedVuvuzela/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVuvuzela/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_vuvuzela,
  author       = {Xu, Hao},
  title        = {{Verified Vuvuzela}: A {Lean~4} Formalization of Dead-Drop Rendezvous Exchange, Single-Honest-Mix Permutation Unlinkability, Additive Dummy Cover Traffic, and Active Message-Drop Noise Floor Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-vuvuzela}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Vuvuzela: Scalable Private Messaging Resistant to Traffic Analysis* by Jelle van den Hooff, David Lazar, Matei Zaharia, and Nickolai Zeldovich (25th ACM Symposium on Operating Systems Principles — SOSP 2015, pp. 137–152). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
