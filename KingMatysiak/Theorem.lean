import KingMatysiak.RegularPoint

/-!
# The King-Matysiak conjecture, with the base point in place

What remains is the topological step `DegreeStep` and Lemma 7 of Song, Chen and Đoković
(`UniqueUpToMonomial H₀`).
-/

namespace KingMatysiak

theorem subspaceForm_of_degreeStep_of_unique (hdeg : DegreeStep)
    (huniq : UniqueUpToMonomial H₀) : SubspaceForm :=
  subspaceForm_of_degreeStep hdeg H₀_inD00 H₀_ne_zero regularAt_H₀ huniq

end KingMatysiak
