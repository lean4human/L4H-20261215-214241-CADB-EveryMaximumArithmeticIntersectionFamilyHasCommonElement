import Mathlib

def erdos272NonemptyArithmeticProgression (S : Finset ℕ) : Prop :=
  ∃ a d length : ℕ, 0 < d ∧ 0 < length ∧
    S = (Finset.range length).image (fun j => a + j * d)

def IsArithInterSet (n : ℕ) (family : Finset (Finset ℕ)) : Prop :=
  family ⊆ (Finset.Icc 1 n).powerset ∧
    (∀ A ∈ family, ∀ B ∈ family, A ≠ B →
      erdos272NonemptyArithmeticProgression (A ∩ B))

noncomputable def maxArithInterCard (n : ℕ) : ℕ :=
  sSup {size : ℕ | ∃ family : Finset (Finset ℕ),
    IsArithInterSet n family ∧ family.card = size}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ family : Finset (Finset ℕ), IsArithInterSet n family →
      family.card = maxArithInterCard n →
      ∃ c ∈ Finset.Icc 1 n, ∀ member ∈ family, c ∈ member
