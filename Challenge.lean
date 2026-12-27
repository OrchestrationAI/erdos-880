module

public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.Order.Archimedean.Basic

public section

/-! Erdős 880. For an infinite additive basis of exact order two, sums of at most two distinct terms have bounded gaps. For every order of at least three there is a basis whose restricted sums have unbounded gaps. For the explicit family at scale q ≥ 4, the cutoffs for bounded gaps and eventual coverage differ by one precisely for odd q ≥ 9. -/

open Finset
namespace Book880

/-- Representation by at most h terms, allowing repetitions. -/
def Rep (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ h ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = n

/-- Infinite asymptotic basis with h the least possible order. -/
def Basis (A : Set ℕ) (h : ℕ) : Prop :=
  A.Infinite ∧ (∃ N, ∀ n ≥ N, Rep A h n) ∧
    ∀ j < h, ∀ N, ∃ n ≥ N, ¬ Rep A j n

/-- Sums of at most h distinct elements. -/
def restricted (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ ∑ x ∈ s, x = n}

/-- Every sufficiently late interval of a fixed length meets B. -/
def bounded (B : Set ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∃ b ∈ B, n ≤ b ∧ b ≤ n+C

/-- Zero and the integer blocks [q^i, 2q^i] with the extra point 3q^i. -/
def family (q : ℕ) : Set ℕ :=
  {x | x = 0 ∨ ∃ i : ℕ, q^i ≤ x ∧ (x ≤ 2*q^i ∨ x = 3*q^i)}

/-- All sufficiently large integers belong to S. -/
def coversTail (S : Set ℕ) := ∃ N : ℕ, ∀ n ≥ N, n ∈ S

variable {q : ℕ}

lemma two {A : Set ℕ} (ha : Basis A 2) :
    ∃ N, ∀ n ≥ N, ∃ b ∈ restricted A 2, n ≤ b ∧ b ≤ n+1 := by
  sorry

theorem erdos_880 : (∀ A, Basis A 2 → bounded (restricted A 2)) ∧
    ∀ h : ℕ, 3 ≤ h → ∃ A, Basis A h ∧ ¬bounded (restricted A h) := by
  sorry

theorem thresholds_all (hq : 4 ≤ q) (k : ℕ) :
    (bounded (restricted (family q) k) ↔ q/2 ≤ k) ∧
    (coversTail (restricted (family q) k) ↔
      (if q ≤ 7 then q/2 else (q+1)/2) ≤ k) := by
  sorry

end Book880
