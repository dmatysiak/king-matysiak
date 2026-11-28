import KingMatysiak.Statement

/-!
# From the matrix form to the subspace form

The matrix form of the King-Matysiak conjecture implies the subspace form: take an orthonormal
basis of the subspace, apply the matrix form to the Gram matrix of its rows and read off the
measurement basis and the new basis from the two unitaries.
-/

open Matrix Kronecker
open scoped ComplexOrder

namespace KingMatysiak

variable {n : ℕ}

/-- `ℂ³ ⊗ ℂⁿ` as a Euclidean space. -/
noncomputable def toEuc (n : ℕ) : State n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin n) :=
  (LinearEquiv.curry ℂ ℂ (Fin 3) (Fin n)).symm.trans
    (WithLp.linearEquiv 2 ℂ (Fin 3 × Fin n → ℂ)).symm

lemma toEuc_apply (φ : State n) (p : Fin 3 × Fin n) : (toEuc n φ).ofLp p = φ p.1 p.2 := rfl

lemma inner_toEuc (φ ψ : State n) : inner ℂ (toEuc n φ) (toEuc n ψ) = ip φ ψ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, toEuc_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma exists_orthonormal (V : Submodule ℂ (State n)) (hV : Module.finrank ℂ V = 3) :
    ∃ ψ : Fin 3 → State n,
      (∀ i, ψ i ∈ V) ∧ ∀ i j, ip (ψ i) (ψ j) = if i = j then 1 else 0 := by
  set W := V.map (toEuc n).toLinearMap with hW
  have hWd : Module.finrank ℂ W = 3 := by rw [hW, LinearEquiv.finrank_map_eq, hV]
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hWd)
  refine ⟨fun i => (toEuc n).symm (b i : EuclideanSpace ℂ _), fun i => ?_, fun i j => ?_⟩
  · obtain ⟨v, hv, hve⟩ := (b i).2
    have : (toEuc n).symm (b i : EuclideanSpace ℂ _) = v := by rw [← hve]; simp
    simpa [this] using hv
  · have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [← h, Submodule.coe_inner, ← inner_toEuc]
    simp

lemma ip_sum_smul (c d : Fin 3 → ℂ) (φ χ : Fin 3 → State n) :
    ip (∑ i, c i • φ i) (∑ j, d j • χ j) = ∑ i, ∑ j, star (c i) * d j * ip (φ i) (χ j) := by
  simp [ip, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, trace_sum,
    mul_assoc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem subspaceForm_of_matrixForm (h : MatrixForm) : SubspaceForm := by
  intro n V hV
  obtain ⟨ψ, hψV, hψ⟩ := exists_orthonormal V hV
  let G : Matrix (Fin n) (Fin 3 × Fin 3) ℂ := Matrix.of fun k p => ψ p.2 p.1 k
  obtain ⟨U, hU, W, hW, hdd⟩ := h (Gᴴ * G) (posSemidef_conjTranspose_mul_self G) (by
    ext i j
    have := hψ i j
    simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply] at this
    simp only [traceA, Matrix.mul_apply, conjTranspose_apply, G, of_apply]
    rw [Finset.sum_comm]
    exact this)
  let ψ' : Fin 3 → State n := fun b => ∑ i, star (W b i) • ψ i
  have hWW : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
  refine ⟨ψ', fun b => V.sum_mem fun i _ => V.smul_mem _ (hψV i), fun b c => ?_, U, hU,
    fun k i j hij => ?_⟩
  · rw [ip_sum_smul]
    simp only [hψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      star_star]
    have := congrFun (congrFun hWW b) c
    simp only [Matrix.mul_apply, conjTranspose_apply] at this
    exact this
  · set G' := G * (U ⊗ₖ W)ᴴ with hG'
    have hlu : lu U W (Gᴴ * G) = G'ᴴ * G' := by
      simp [lu, hG', conjTranspose_mul, Matrix.mul_assoc]
    have hcond : ∀ m k i, G' m (k, i) = cond (U k) (ψ' i) m := by
      intro m k i
      simp only [hG', cond, vecMul, dotProduct, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ψ', G,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, kroneckerMap_apply,
        conjTranspose_apply, Pi.star_apply, star_mul']
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    have h0 := hdd k i j hij
    rw [hlu, Matrix.mul_apply] at h0
    simp only [conjTranspose_apply, hcond] at h0
    simpa [dotProduct] using h0

end KingMatysiak
