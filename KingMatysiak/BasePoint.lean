import KingMatysiak.Main

/-!
# The base point

The matrix `H₀` of Song, Chen and Đoković (arXiv:2307.01980, equation (11)):

```
1  0  0  0  0  0  0  0  0
0  0  0  0  0  i  2  0  0
0  0 -1  0  0  0  0  0  0
0  0  0  0  0  0  0  0  0
0  0  0  0 -1  0  0  0  0
0 -i  0  0  0  1  1  0  0
0  2  0  0  0  1 -1  0  0
0  0  0  0  0  0  0  1  0
0  0  0  0  0  0  0  0  0
```

It is stored as a `3 × 3` array of `3 × 3` blocks, the pair `(a, b)` being row `3a + b`.
-/

open Matrix Kronecker

namespace KingMatysiak

/-- The blocks of `H₀`. -/
def H₀blocks : Fin 3 → Fin 3 → M3 :=
  ![![!![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 0, 0; 0, 0, Complex.I; 0, 0, 0],
      !![0, 0, 0; 2, 0, 0; 0, 0, 0]],
    ![!![0, 0, 0; 0, 0, 0; 0, -Complex.I, 0], !![0, 0, 0; 0, -1, 0; 0, 0, 1],
      !![0, 0, 0; 0, 0, 0; 1, 0, 0]],
    ![!![0, 2, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 0, 0, 0],
      !![-1, 0, 0; 0, 1, 0; 0, 0, 0]]]

/-- The base point `H₀`. -/
def H₀ : Op := Matrix.of fun p q => H₀blocks p.1 q.1 p.2 q.2

lemma H₀blocks_star : ∀ a a' b b', star (H₀blocks a' a b' b) = H₀blocks a a' b b' := by
  simp [Fin.forall_fin_succ, H₀blocks, Complex.conj_ofNat]

lemma H₀_isHermitian : H₀.IsHermitian := by
  ext p q
  exact H₀blocks_star _ _ _ _

lemma H₀_isDD : IsDD H₀ := by
  intro a b b' h
  fin_cases a <;> fin_cases b <;> fin_cases b' <;> simp_all [H₀, H₀blocks]

lemma traceA_H₀ : traceA H₀ = 0 := by
  ext b b'
  fin_cases b <;> fin_cases b' <;> simp [traceA, Fin.sum_univ_three, H₀, H₀blocks]

lemma traceB_H₀ : traceB H₀ = 0 := by
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [traceB, Fin.sum_univ_three, H₀, H₀blocks]

lemma H₀_inD00 : InD00 H₀ := ⟨⟨H₀_isHermitian, traceA_H₀, traceB_H₀⟩, H₀_isDD⟩

lemma H₀_ne_zero : H₀ ≠ 0 := by
  intro h
  have h1 : H₀ (0, 0) (0, 0) = 1 := by simp [H₀, H₀blocks]
  rw [h] at h1
  simp at h1

end KingMatysiak
