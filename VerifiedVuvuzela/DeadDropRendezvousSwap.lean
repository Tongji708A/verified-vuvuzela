import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Symmetric dead-drop mailbox rendezvous (Vuvuzela, van den Hooff et al., SOSP 2015).

Two clients deposit messages at one mailbox. The server returns each client the
other client's deposit. A shared Diffie–Hellman value names the mailbox. A lone
occupant is answered with a fixed dummy, and peeling a three-layer return onion
restores the plaintext.
-/

namespace VerifiedVuvuzela.DeadDropRendezvousSwap

/-- Exchange the two deposits so each client receives the counterparty message. -/
def deadDropSwap {α : Type} (mA mB : α) : α × α :=
  (mB, mA)

theorem deadDropSwap_delivers_counterparty_messages {α : Type} (mA mB : α) :
    (deadDropSwap mA mB).1 = mB ∧ (deadDropSwap mA mB).2 = mA := by
  simp [deadDropSwap]

theorem deadDropSwap_involutive {α : Type} (mA mB : α) :
    let p := deadDropSwap mA mB
    deadDropSwap p.1 p.2 = (mA, mB) := by
  simp [deadDropSwap]

/-- Dead-drop identifier `pub * priv` from a Diffie–Hellman share. -/
def dhDrop {R : Type} [Mul R] (pub priv : R) : R :=
  pub * priv

theorem shared_dh_secret_matches_drop_id {R : Type} [CommRing R] (a b g : R) :
    dhDrop (a * g) b = dhDrop (b * g) a := by
  unfold dhDrop
  ring

/-- A mailbox with one real occupant answers with the fixed dummy `0`. -/
def singleDrop (m : ℤ) : ℤ :=
  let _ := m
  0

theorem idle_single_occupant_receives_dummy (m : ℤ) : singleDrop m = 0 :=
  rfl

theorem reverse_return_onion_restores_plaintext {G : Type} [AddCommGroup G]
    (ct k1 k2 k3 : G) :
    (((ct + k3) + k2) + k1) - k1 - k2 - k3 = ct := by
  abel

end VerifiedVuvuzela.DeadDropRendezvousSwap
