import Mathlib

/-!
# The King-Matysiak conjecture

Statement of the conjecture of King and Matysiak (arXiv:quant-ph/0510004), proven by
Song, Chen and Đoković (arXiv:2307.01980): every three-dimensional subspace of `ℂ³ ⊗ ℂⁿ`
has an orthonormal basis that is distinguishable under one-way LOCC, measuring first on `ℂ³`.
-/

open Matrix Kronecker
open scoped ComplexOrder

namespace KingMatysiak

variable {n : ℕ}

/-- A vector of `ℂ³ ⊗ ℂⁿ`, given by its `3 × n` coefficient matrix. -/
abbrev State (n : ℕ) := Matrix (Fin 3) (Fin n) ℂ

/-- The inner product on `ℂ³ ⊗ ℂⁿ`. -/
def ip (φ ψ : State n) : ℂ := (φᴴ * ψ).trace

/-- The unnormalised state left on `ℂⁿ` when the measurement on `ℂ³` gives outcome `a`. -/
def cond (a : Fin 3 → ℂ) (ψ : State n) : Fin n → ℂ := star a ᵥ* ψ

/-- Three states are distinguishable under one-way LOCC: some orthonormal measurement basis of
`ℂ³` (the rows of `U`) leaves pairwise orthogonal states on `ℂⁿ` for every outcome. -/
def OneWayDistinguishable (ψ : Fin 3 → State n) : Prop :=
  ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∀ k i j, i ≠ j →
    star (cond (U k) (ψ i)) ⬝ᵥ cond (U k) (ψ j) = 0

/-- Subspace form of the King-Matysiak conjecture. -/
def SubspaceForm : Prop :=
  ∀ (n : ℕ) (V : Submodule ℂ (State n)), Module.finrank ℂ V = 3 →
    ∃ ψ : Fin 3 → State n,
      (∀ i, ψ i ∈ V) ∧ (∀ i j, ip (ψ i) (ψ j) = if i = j then 1 else 0) ∧
        OneWayDistinguishable ψ

/-- An operator on `ℂ³ ⊗ ℂ³`, indexed by pairs `(a, b)` with `a` the first factor. -/
abbrev Op := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ

/-- The partial trace over the first factor: the sum of the diagonal blocks. -/
def traceA (M : Op) : Matrix (Fin 3) (Fin 3) ℂ := fun b b' => ∑ a, M (a, b) (a, b')

/-- The partial trace over the second factor. -/
def traceB (M : Op) : Matrix (Fin 3) (Fin 3) ℂ := fun a a' => ∑ b, M (a, b) (a', b)

/-- A dd-matrix: every diagonal block is diagonal. -/
def IsDD (M : Op) : Prop := ∀ a b b', b ≠ b' → M (a, b) (a, b') = 0

/-- The local unitary action `(U, V) • M = (U ⊗ V) M (U ⊗ V)†`. -/
def lu (U V : Matrix (Fin 3) (Fin 3) ℂ) (M : Op) : Op := (U ⊗ₖ V) * M * (U ⊗ₖ V)ᴴ

/-- `M` is LU-equivalent to a dd-matrix. -/
def LUEquivDD (M : Op) : Prop :=
  ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∃ V ∈ unitaryGroup (Fin 3) ℂ, IsDD (lu U V M)

/-- Matrix form of the King-Matysiak conjecture. -/
def MatrixForm : Prop := ∀ M : Op, M.PosSemidef → traceA M = 1 → LUEquivDD M

end KingMatysiak
