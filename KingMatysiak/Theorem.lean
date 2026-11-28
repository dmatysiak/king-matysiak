import KingMatysiak.Unique

/-!
# The King-Matysiak conjecture, conditional on the topological step

Everything except `DegreeStep` is proven: the reduction to the traceless matrix form, the
passage from the matrix form to subspaces and the two facts about the base point `H₀` that
`DegreeStep` asks for (`regularAt_H₀` and `uniqueUpToMonomial_H₀`).
-/

namespace KingMatysiak

/-- Every three-dimensional subspace of `ℂ³ ⊗ ℂⁿ` has an orthonormal basis distinguishable under
one-way LOCC, given the topological step of Song, Chen and Đoković. -/
theorem king_matysiak (hdeg : DegreeStep) : SubspaceForm :=
  subspaceForm_of_degreeStep hdeg H₀_inD00 H₀_ne_zero regularAt_H₀ uniqueUpToMonomial_H₀

end KingMatysiak
