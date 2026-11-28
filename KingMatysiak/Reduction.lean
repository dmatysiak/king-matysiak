import KingMatysiak.Statement

/-!
# Reduction to the traceless case

Lemma 6 of Song, Chen and Đoković (arXiv:2307.01980), in the direction the proof uses: it suffices
to treat Hermitian operators whose two partial traces vanish.
-/

open Matrix Kronecker
open scoped ComplexOrder

namespace KingMatysiak

/-- Every Hermitian operator with both partial traces zero is LU-equivalent to a dd-matrix. -/
def TracelessForm : Prop :=
  ∀ N : Op, N.IsHermitian → traceA N = 0 → traceB N = 0 → LUEquivDD N

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

lemma lu_sub (U V : M3) (M N : Op) : lu U V (M - N) = lu U V M - lu U V N := by
  simp [lu, Matrix.mul_sub, Matrix.sub_mul]

lemma lu_kronecker (U V X Y : M3) :
    lu U V (X ⊗ₖ Y) = (U * X * Uᴴ) ⊗ₖ (V * Y * Vᴴ) := by
  simp [lu, conjTranspose_kronecker, ← mul_kronecker_mul]

lemma traceA_kronecker (X Y : M3) : traceA (X ⊗ₖ Y) = X.trace • Y := by
  ext b b'; simp [traceA, trace, Finset.sum_mul]

lemma traceB_kronecker (X Y : M3) : traceB (X ⊗ₖ Y) = Y.trace • X := by
  ext a a'; simp [traceB, trace, Finset.mul_sum, mul_comm]

lemma traceA_sub (M N : Op) : traceA (M - N) = traceA M - traceA N := by
  ext b b'; simp [traceA, Finset.sum_sub_distrib]

lemma traceB_sub (M N : Op) : traceB (M - N) = traceB M - traceB N := by
  ext a a'; simp [traceB, Finset.sum_sub_distrib]

lemma trace_traceA (M : Op) : (traceA M).trace = M.trace := by
  simp only [traceA, trace, diag_apply, Fintype.sum_prod_type]; exact Finset.sum_comm

lemma trace_traceB (M : Op) : (traceB M).trace = M.trace := by
  simp only [traceB, trace, diag_apply, Fintype.sum_prod_type]

lemma isHermitian_traceB {M : Op} (hM : M.IsHermitian) : (traceB M).IsHermitian := by
  ext a a'
  simp only [conjTranspose_apply, traceB, star_sum]
  exact Finset.sum_congr rfl fun b _ => hM.apply _ _

theorem matrixForm_of_tracelessForm (h : TracelessForm) : MatrixForm := by
  intro M hM hA
  have hX : (traceB M).trace = 3 := by rw [trace_traceB, ← trace_traceA, hA]; simp
  have hXh := isHermitian_traceB hM.isHermitian
  set X := traceB M
  set J : M3 := (3 : ℂ)⁻¹ • 1 with hJ
  have hJh : J.IsHermitian := by
    rw [hJ, IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
  have hJt : J.trace = 1 := by simp [hJ, trace_smul]
  obtain ⟨U, hU, V, hV, hdd⟩ := h (M - X ⊗ₖ J)
    (hM.isHermitian.sub (by
      simp [IsHermitian, conjTranspose_kronecker, hXh.eq, hJh.eq]))
    (by rw [traceA_sub, traceA_kronecker, hA, hX, hJ]; ext i j; simp)
    (by rw [traceB_sub, traceB_kronecker, hJt]; simp [X])
  refine ⟨U, hU, V, hV, fun a b b' hb => ?_⟩
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  have key : lu U V M = lu U V (M - X ⊗ₖ J) + (U * X * Uᴴ) ⊗ₖ J := by
    rw [lu_sub, lu_kronecker, hJ]; simp [hVV]
  rw [key, Matrix.add_apply, hdd a b b' hb]
  simp [hJ, one_apply_ne hb]

end KingMatysiak
