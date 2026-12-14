import Mathlib

def wishpool_target_prop : Prop := (
(
  let hasOneRookOnEachSide (n : ℕ) (black : Fin n) (hasRook : Fin n → Prop) : Prop :=
    ((∃ i : Fin n, i < black) → ∃! i : Fin n, i < black ∧ hasRook i) ∧
    ((∃ i : Fin n, black < i) → ∃! i : Fin n, black < i ∧ hasRook i)
  let isCompletePlacement (n : ℕ) (w : Equiv.Perm (Fin n))
      (rooks : Finset (Fin n × Fin n)) : Prop :=
    (∀ p ∈ rooks, p.2 ≠ w p.1) ∧
    (∀ row : Fin n, hasOneRookOnEachSide n (w row)
      (fun col => (row, col) ∈ rooks)) ∧
    (∀ col : Fin n, hasOneRookOnEachSide n (w.symm col)
      (fun row => (row, col) ∈ rooks))
  let rookCount (n : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
    Nat.card {rooks : Finset (Fin n × Fin n) // isCompletePlacement n w rooks}
  let hasBalancedEndBlocks (n : ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
    ∃ m : ℕ, 0 < m ∧ 2 * m ≤ n ∧
      ∀ i : Fin n,
        (w i).val =
          if i.val < m then
            m - 1 - i.val
          else if n - m ≤ i.val then
            (n - m) + (n - 1 - i.val)
          else
            i.val
  ∀ n : ℕ, 0 < n →
    ∃ w : Equiv.Perm (Fin n),
      ((n = 1 ∧ w = Equiv.refl (Fin n)) ∨ (2 ≤ n ∧ hasBalancedEndBlocks n w)) ∧
      (∀ v : Equiv.Perm (Fin n), rookCount n v ≤ rookCount n w)
)
)
