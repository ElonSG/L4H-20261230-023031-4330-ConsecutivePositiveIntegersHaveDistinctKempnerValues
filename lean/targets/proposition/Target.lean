import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card

def sameKempnerValue (a b : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ a ∣ m.factorial ∧ b ∣ m.factorial ∧
    ∀ j : ℕ, 0 < j → j < m → ¬ a ∣ j.factorial ∧ ¬ b ∣ j.factorial

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ sameKempnerValue k (k + 1)
