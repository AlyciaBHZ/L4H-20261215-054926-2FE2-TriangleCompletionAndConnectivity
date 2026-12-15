import Mathlib

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    (Relation.ReflTransGen (fills 3) G ⊤ ↔ G.Connected)