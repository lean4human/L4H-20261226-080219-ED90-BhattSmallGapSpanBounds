import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Nth

noncomputable def bhattPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def bhattCluster (d i n : ℕ) : Prop :=
  0 < n ∧
  (i = 0 ∨ bhattPrime (i - 1) + d < bhattPrime i) ∧
  (∀ j : ℕ, j + 1 < n → bhattPrime (i + j + 1) ≤ bhattPrime (i + j) + d) ∧
  bhattPrime (i + n - 1) + d < bhattPrime (i + n)

noncomputable def bhattSpan (i n : ℕ) : ℕ :=
  bhattPrime (i + n - 1) - bhattPrime i

def bhattUnique (d a b : ℕ) : Prop :=
  (∃ n : ℕ, bhattCluster d 0 n ∧ bhattSpan 0 n = a) ∧
  ∀ i n : ℕ, 0 < i → bhattCluster d i n → bhattSpan i n ≤ b ∧ bhattSpan i n < a

def wishpool_target_prop : Prop :=
  bhattUnique 2 5 2 ∧ bhattUnique 4 21 16 ∧ bhattUnique 6 87 78 ∧
  (∃ n : ℕ, bhattCluster 10 0 n ∧ bhattSpan 0 n = 111) ∧
  ∃ i n : ℕ, 0 < i ∧ bhattCluster 10 i n ∧ bhattPrime i = 331 ∧
    bhattPrime (i + n - 1) = 467 ∧ bhattSpan i n = 136
