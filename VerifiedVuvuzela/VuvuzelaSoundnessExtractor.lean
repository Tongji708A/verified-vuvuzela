import Mathlib.Algebra.Group.Basic

/-!
Soundness gaps for Vuvuzela dead-drop occupancy (van den Hooff et al., SOSP 2015).

Without cover traffic, the exit mix sees `N - C_real` occupied drops and recovers
the exact conversation count. Noise added before a corrupt mix is shifted by an
active drop; noise added after the drop absorbs that loss. Differential-privacy
budgets add across rounds.
-/

namespace VerifiedVuvuzela.VuvuzelaSoundnessExtractor

/-- Occupied dead drops with zero cover: unpaired users plus one drop per real pair. -/
def occupied (N C_real : ℕ) : ℕ :=
  (N - 2 * C_real) + C_real

/-- Zero cover on both histogram bins lets the exit mix read `C_real` off `N - occ`. -/
theorem zero_cover_noise_leaks_exact_conversation_count
    (N C_real d1 d2 : ℕ)
    (hd : d1 = 0 ∧ d2 = 0)
    (hN : 2 * C_real ≤ N) :
    N - occupied N C_real = C_real + d1 + d2 := by
  rcases hd with ⟨h1, h2⟩
  unfold occupied
  omega

/-- Idle `C = 0` occupies all `10` drops; one Alice–Bob dial occupies `9`. -/
theorem zero_noise_distinguishes_alice_bob_dialing :
    occupied 10 0 = 10 ∧ occupied 10 1 = 9 ∧ occupied 10 1 ≠ occupied 10 0 := by
  decide

/-- Noise before a drop is shifted by one; noise after the drop absorbs that loss. -/
theorem pre_corrupt_noise_vulnerable_to_drop_tagging
    (N d d_after : ℕ) (hN : 1 ≤ N) (h : 1 ≤ d_after) :
    (N + d) - 1 = (N - 1) + d ∧
      (N - 1) + d_after = N + (d_after - 1) := by
  omega

/-- A per-round budget `eps1 ≤ eps2` scales by the number of rounds. -/
theorem privacy_budget_composition_across_rounds
    (k eps1 eps2 : ℕ) (h : eps1 ≤ eps2) :
    k * eps1 ≤ k * eps2 :=
  Nat.mul_le_mul_left k h

end VerifiedVuvuzela.VuvuzelaSoundnessExtractor
