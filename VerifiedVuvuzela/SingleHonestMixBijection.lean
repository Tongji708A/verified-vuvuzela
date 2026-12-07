import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Single honest mix in a three-mix Vuvuzela cascade (van den Hooff et al., SOSP 2015).

Each mix applies a modular shift of the slot index. With batch size `n > 0`,
the cascade `π_3 ∘ π_2 ∘ π_1` sends `x` to `(x + s1 + s_hon + s3) % n`.
An honest middle shift can hit any legal output slot, the composed map stays
bijective, and the batch cardinality is unchanged. If only two of the three
mixes are corrupt, at least one mix stays honest. If every shift is known,
the input slot is recovered exactly.
-/

namespace VerifiedVuvuzela.SingleHonestMixBijection

theorem honest_middle_mix_hits_any_target_slot
    (n s1 s3 x y s_hon : ℤ) (hn : 0 < n) (hy : 0 ≤ y ∧ y < n)
    (hs : s_hon = y - x - s1 - s3) :
    (x + s1 + s_hon + s3) % n = y := by
  have hsum : x + s1 + s_hon + s3 = y := by
    rw [hs]
    ring
  rw [hsum]
  exact Int.emod_eq_of_lt hy.1 (And.right (And.right (And.intro hn hy)))

theorem function_bijective_comp_three_mixes {α : Type} {p1 p2 p3 : α → α}
    (h1 : Function.Bijective p1) (h2 : Function.Bijective p2)
    (h3 : Function.Bijective p3) :
    Function.Bijective (p3 ∘ p2 ∘ p1) :=
  (h3.comp h2).comp h1

theorem cascade_preserves_batch_cardinality (S : Finset ℕ) (perm : ℕ → ℕ)
    (hperm : Function.Injective perm) :
    (S.image perm).card = S.card :=
  Finset.card_image_of_injective S hperm

theorem one_of_three_honest_when_two_corrupt (s c : ℕ) (hs : s = 3) (hc : c ≤ 2) :
    1 ≤ s - c := by
  omega

theorem all_three_corrupt_leaks_exact_link (x s1 s2 s3 : ℤ) :
    ((x + s1 + s2 + s3) - s3 - s2 - s1 : ℤ) = x := by
  ring

end VerifiedVuvuzela.SingleHonestMixBijection
