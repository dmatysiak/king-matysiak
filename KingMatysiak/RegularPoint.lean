import KingMatysiak.BasePoint

/-!
# The base point is regular

The derivative of `(U, V, H) ↦ lu U V H` at `(1, 1, H₀)` maps onto `ℳ₀₀`. Given `N` in `ℳ₀₀` we
choose skew-Hermitian `X` and `Y` with zero diagonal whose commutator with `H₀` agrees with `N`
on the off-diagonal entries of the diagonal blocks, so the difference lies in `𝒟₀₀`.
-/

open Matrix Kronecker

namespace KingMatysiak

/-- The commutator of `X ⊗ 1 + 1 ⊗ Y` with `H`. -/
def comm (X Y : M3) (H : Op) : Op :=
  (X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y) * H - H * (X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y)

lemma kron_one_mul_apply (X : M3) (H : Op) (a b : Fin 3) (q : Fin 3 × Fin 3) :
    ((X ⊗ₖ (1 : M3)) * H) (a, b) q = ∑ c, X a c * H (c, b) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

lemma one_kron_mul_apply (Y : M3) (H : Op) (a b : Fin 3) (q : Fin 3 × Fin 3) :
    (((1 : M3) ⊗ₖ Y) * H) (a, b) q = ∑ d, Y b d * H (a, d) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

lemma mul_kron_one_apply (X : M3) (H : Op) (p : Fin 3 × Fin 3) (a b : Fin 3) :
    (H * (X ⊗ₖ (1 : M3))) p (a, b) = ∑ c, H p (c, b) * X c a := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

lemma mul_one_kron_apply (Y : M3) (H : Op) (p : Fin 3 × Fin 3) (a b : Fin 3) :
    (H * ((1 : M3) ⊗ₖ Y)) p (a, b) = ∑ d, H p (a, d) * Y d b := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

lemma comm_apply (X Y : M3) (H : Op) (a b a' b' : Fin 3) :
    comm X Y H (a, b) (a', b') =
      ∑ c, X a c * H (c, b) (a', b') + ∑ d, Y b d * H (a, d) (a', b')
        - (∑ c, H (a, b) (c, b') * X c a' + ∑ d, H (a, b) (a', d) * Y d b') := by
  simp only [comm, Matrix.sub_apply, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
    kron_one_mul_apply, one_kron_mul_apply, mul_kron_one_apply, mul_one_kron_apply]

lemma comm_isHermitian {X Y : M3} {H : Op} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (hH : H.IsHermitian) :
    (comm X Y H).IsHermitian := by
  have hA : (X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y)ᴴ = -(X ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ Y) := by
    have e1 : (-X) ⊗ₖ (1 : M3) = -(X ⊗ₖ (1 : M3)) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]
    have e2 : (1 : M3) ⊗ₖ (-Y) = -((1 : M3) ⊗ₖ Y) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]
    rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hX, hY, e1, e2, neg_add]
  rw [IsHermitian, comm, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA, hH.eq,
    Matrix.mul_neg, Matrix.neg_mul]
  abel

lemma traceA_comm (X Y : M3) (H : Op) :
    traceA (comm X Y H) = Y * traceA H - traceA H * Y := by
  ext b b'
  simp only [traceA, comm_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

lemma traceB_comm (X Y : M3) (H : Op) :
    traceB (comm X Y H) = X * traceB H - traceB H * X := by
  ext a a'
  simp only [traceB, comm_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- A Hermitian operator with `traceA = 0` is a dd-matrix once the strictly upper entries of its
first two diagonal blocks vanish. -/
lemma isDD_of {K : Op} (hH : K.IsHermitian) (hA : traceA K = 0)
    (h : ∀ a b b', a ≠ 2 → b < b' → K (a, b) (a, b') = 0) : IsDD K := by
  have up : ∀ a b b', b < b' → K (a, b) (a, b') = 0 := by
    intro a b b' hb
    by_cases ha : a = 2
    · subst ha
      have := congrFun (congrFun hA b) b'
      simp only [traceA, Fin.sum_univ_three, Matrix.zero_apply] at this
      rw [h 0 b b' (by decide) hb, h 1 b b' (by decide) hb] at this
      simpa using this
    · exact h a b b' ha hb
  intro a b b' hb
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · exact up a b b' hlt
  · rw [← hH.apply, up a b' b hgt, star_zero]

/-- A `3 × 3` matrix with zero diagonal. -/
def offDiag (u u' v w : ℂ) : M3 := !![0, u, v; u', 0, w; -star v, -star w, 0]

lemma offDiag_skew {u u' v w : ℂ} (h : u' = -star u) :
    (offDiag u u' v w)ᴴ = -offDiag u u' v w := by
  subst h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [offDiag]

theorem regularAt_H₀ : RegularAt H₀ := by
  rintro N ⟨hN, hNA, hNB⟩
  let z : ℂ := 2 * N (0, 1) (0, 2) + N (1, 1) (1, 2)
  let X : M3 := offDiag (Complex.I * star z) (Complex.I * z)
    ((N (0, 0) (0, 1) - N (1, 0) (1, 1)) / 2) (N (0, 0) (0, 2) / 2 + N (1, 0) (1, 2))
  let Y : M3 := offDiag (-N (1, 0) (1, 1)) (-star (-N (1, 0) (1, 1)))
    (-N (0, 0) (0, 2) / 2) (N (0, 1) (0, 2) + N (1, 1) (1, 2))
  have hX : Xᴴ = -X := offDiag_skew (by simp)
  have hY : Yᴴ = -Y := offDiag_skew rfl
  have hC := comm_isHermitian hX hY H₀_isHermitian
  have hKA : traceA (N - comm X Y H₀) = 0 := by
    rw [traceA_sub, hNA, traceA_comm, traceA_H₀]; simp
  have hKB : traceB (N - comm X Y H₀) = 0 := by
    rw [traceB_sub, hNB, traceB_comm, traceB_H₀]; simp
  refine ⟨X, Y, N - comm X Y H₀, hX, hY, ⟨⟨hN.sub hC, hKA, hKB⟩, isDD_of (hN.sub hC) hKA ?_⟩, ?_⟩
  · intro a b b' ha hb
    rw [Matrix.sub_apply, comm_apply, sub_eq_zero]
    fin_cases a <;> fin_cases b <;> fin_cases b' <;>
      first
      | exact absurd rfl ha
      | exact absurd hb (by decide)
      | (simp only [Fin.sum_univ_three]
         simp [X, Y, offDiag, H₀, H₀blocks]
         first
         | done
         | (apply Complex.ext <;> simp [z] <;> ring))
  · change N = comm X Y H₀ + (N - comm X Y H₀)
    abel

end KingMatysiak
