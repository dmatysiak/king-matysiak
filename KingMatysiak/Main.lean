import KingMatysiak.Reduction
import KingMatysiak.Subspace

/-!
# The King-Matysiak conjecture, conditional on the topological step

The proof of Song, Chen and Đoković (arXiv:2307.01980, Appendix A) shows that the map
`(U, V, H) ↦ (U ⊗ V) H (U ⊗ V)†` from `SU(3) × SU(3) × 𝒟₀₀` to `ℳ₀₀` is onto. It passes to
projective spaces and to the quotient by the group of monomial matrices and applies the mod 2
degree: a smooth map between compact manifolds of equal dimension with a connected target, having
a regular value with exactly one preimage, is onto.

Mathlib has neither the quotient manifold theorem nor the mod 2 degree, so that step is the
hypothesis `DegreeStep`, stated in matrix terms. Its two premises about the base point `H₀` are
elementary: `RegularAt` (the derivative at `(1, 1, H₀)` is onto) and `UniqueUpToMonomial`
(Lemma 7 of the paper).
-/

open Matrix Kronecker
open scoped ComplexOrder

namespace KingMatysiak

/-- The space `ℳ₀₀`: Hermitian operators with both partial traces zero. -/
def InM00 (N : Op) : Prop := N.IsHermitian ∧ traceA N = 0 ∧ traceB N = 0

/-- The space `𝒟₀₀`: the dd-matrices of `ℳ₀₀`. -/
def InD00 (H : Op) : Prop := InM00 H ∧ IsDD H

/-- Each row has at most one nonzero entry. For a unitary matrix this says it is monomial: one
nonzero entry in each row and each column. -/
def IsMonomial (U : M3) : Prop := ∀ i j k, j ≠ k → U i j * U i k = 0

/-- The derivative of `(U, V, H) ↦ lu U V H` at `(1, 1, H₀)` maps onto `ℳ₀₀`. Tangent vectors are
`(X, Y, K)` with `X` and `Y` skew-Hermitian and `K` in `𝒟₀₀`. -/
def RegularAt (H₀ : Op) : Prop :=
  ∀ N, InM00 N → ∃ (X Y : M3) (K : Op), Xᴴ = -X ∧ Yᴴ = -Y ∧ InD00 K ∧
    N = (X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y) * H₀ - H₀ * (X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y) + K

/-- Every way of reaching `H₀` from a dd-matrix by local unitaries uses monomial unitaries. -/
def UniqueUpToMonomial (H₀ : Op) : Prop :=
  ∀ U ∈ unitaryGroup (Fin 3) ℂ, ∀ V ∈ unitaryGroup (Fin 3) ℂ, ∀ H, InD00 H →
    lu U V H = H₀ → IsMonomial U ∧ IsMonomial V

/-- The topological step: a base point of `𝒟₀₀` that is regular and has a unique preimage up to
monomial matrices forces every element of `ℳ₀₀` to be LU-equivalent to a dd-matrix. -/
def DegreeStep : Prop :=
  ∀ H₀ : Op, InD00 H₀ → H₀ ≠ 0 → RegularAt H₀ → UniqueUpToMonomial H₀ → TracelessForm

/-- The King-Matysiak conjecture, given the topological step and a suitable base point. -/
theorem subspaceForm_of_degreeStep (hdeg : DegreeStep) {H₀ : Op} (hD : InD00 H₀) (h0 : H₀ ≠ 0)
    (hreg : RegularAt H₀) (huniq : UniqueUpToMonomial H₀) : SubspaceForm :=
  subspaceForm_of_matrixForm (matrixForm_of_tracelessForm (hdeg H₀ hD h0 hreg huniq))

end KingMatysiak
