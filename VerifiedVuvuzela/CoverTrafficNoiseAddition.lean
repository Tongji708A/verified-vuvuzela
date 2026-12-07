import Mathlib.Algebra.Group.Basic

/-!
Cover-traffic noise at an honest Vuvuzela mix (van den Hooff et al., SOSP 2015).

Each honest mix adds non-negative dummy dead-drops: `d1` singletons and `d2`
pair mailboxes. The exit histogram therefore depends on the real conversation
count only through a sum with that noise. Two neighboring real counts can
produce the same observed sizes.
-/

namespace VerifiedVuvuzela.CoverTrafficNoiseAddition

/-- Observed size-1 dead-drops: unpaired users plus singleton dummy drops. -/
def obs1 (N C_real d1 : ℕ) : ℕ :=
  (N - 2 * C_real) + d1

/-- Observed size-2 dead-drops: real conversations plus pair dummy drops. -/
def obs2 (C_real d2 : ℕ) : ℕ :=
  C_real + d2

/-- Two different real conversation counts yield the same exit histogram.

One extra real pair removes two singleton users and adds one size-2 drop.
Raising singleton noise by `2` and lowering pair noise by `1` restores both
observed counts, so `C_real` and `C_real + 1` are indistinguishable. -/
theorem cover_traffic_indistinguishable_neighboring_worlds
    (N C_real d1 d2 : ℕ) (hN : 2 * (C_real + 1) ≤ N) :
    (obs1 N C_real d1, obs2 C_real (d2 + 1)) =
      (obs1 N (C_real + 1) (d1 + 2), obs2 (C_real + 1) d2) := by
  unfold obs1 obs2
  ext <;> simp <;> omega

/-- Later non-negative mix noise cannot cancel an earlier mix's noise. -/
theorem multi_mix_noise_accumulates (C_real n1 n2 n3 : ℕ) :
    (C_real + n1) + n2 + n3 ≥ C_real + n2 := by
  omega

/-- Messages leaving the mix equal the input batch plus the dummy messages. -/
theorem total_messages_at_exit (N C_real d1 d2 : ℕ) (hN : 2 * C_real ≤ N) :
    obs1 N C_real d1 + 2 * obs2 C_real d2 = N + d1 + 2 * d2 := by
  unfold obs1 obs2
  omega

/-- Non-negative pair noise never lowers the observed size-2 count. -/
theorem nonneg_noise_never_reduces_drop_counts (C_real d2 : ℕ) :
    C_real ≤ obs2 C_real d2 := by
  unfold obs2
  omega

/-- Concrete neighboring worlds: 10 vs 11 real conversations, same histogram. -/
theorem concrete_neighbor_ambiguity_example :
    (obs1 100 10 20, obs2 10 15) = (obs1 100 11 22, obs2 11 14) := by
  decide

end VerifiedVuvuzela.CoverTrafficNoiseAddition
