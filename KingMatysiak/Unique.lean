import KingMatysiak.RegularPoint
import KingMatysiak.RowCore

/-!
# Lemma 7: the preimage of the base point is unique up to monomial matrices

If `lu U V H = H₀` with `H` a dd-matrix, then `H = lu U† V† H₀`. Its diagonal blocks are
`V† (Emat w) V` for the rows `w` of `U†`, so the `Emat w` commute pairwise and `row_core` makes
every row of `U†` monomial. The blocks are then diagonal with distinct entries, which makes `V`
monomial too.
-/

open Matrix Kronecker

namespace KingMatysiak

lemma unitary_mul_conj {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU

lemma unitary_conj_mul {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU

lemma lu_lu (U' V' U V : M3) (M : Op) : lu U' V' (lu U V M) = lu (U' * U) (V' * V) M := by
  rw [lu, lu, lu, mul_kronecker_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma lu_one (M : Op) : lu 1 1 M = M := by
  simp [lu]

/-- The `(a, a')` block of an operator. -/
def block (M : Op) (a a' : Fin 3) : M3 := Matrix.of fun d d' => M (a, d) (a', d')

lemma lu_one_left_apply (X : M3) (M : Op) (a a' b b' : Fin 3) :
    lu 1 X M (a, b) (a', b') = (X * block M a a' * Xᴴ) b b' := by
  simp only [lu, conjTranspose_kronecker, conjTranspose_one]
  rw [mul_one_kron_apply]
  simp only [one_kron_mul_apply]
  simp only [Matrix.mul_apply, block, of_apply]

lemma block_lu_H₀ (W : M3) (a : Fin 3) :
    block (lu W 1 H₀) a a = Emat (W a 0) (W a 1) (W a 2) := by
  ext d d'
  simp only [block, of_apply, lu, conjTranspose_kronecker, conjTranspose_one]
  rw [mul_kron_one_apply]
  simp only [kron_one_mul_apply, Fin.sum_univ_three, conjTranspose_apply, H₀, of_apply]
  fin_cases d <;> fin_cases d' <;> simp [H₀blocks, Emat] <;>
    first
    | ring1
    | (left; ring1)

lemma pair_of_three {x : Fin 3 → ℂ} (h01 : x 0 * x 1 = 0) (h02 : x 0 * x 2 = 0)
    (h12 : x 1 * x 2 = 0) : ∀ i k, i ≠ k → x i * x k = 0 := by
  have h10 : x 1 * x 0 = 0 := by rw [mul_comm]; exact h01
  have h20 : x 2 * x 0 = 0 := by rw [mul_comm]; exact h02
  have h21 : x 2 * x 1 = 0 := by rw [mul_comm]; exact h12
  intro i k h
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl h
    | exact h01 | exact h02 | exact h12 | exact h10 | exact h20 | exact h21

/-- A unitary matrix whose columns each have at most one nonzero entry is monomial. -/
lemma rows_of_cols {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hcol : ∀ j i k, i ≠ k → U i j * U k j = 0) : IsMonomial U := by
  intro r j j' hj
  by_cases h : U r j = 0
  · rw [h, zero_mul]
  · have := congrFun (congrFun (unitary_conj_mul hU) j) j'
    rw [Matrix.mul_apply, Matrix.one_apply_ne hj, Finset.sum_eq_single r] at this
    · rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by simpa [conjTranspose_apply] using h') h
      · rw [h', mul_zero]
    · intro k _ hk
      rcases mul_eq_zero.mp (hcol j k r hk) with h' | h'
      · simp [conjTranspose_apply, h']
      · exact absurd h' h
    · simp

lemma Emat_off {a b c : ℂ} (hab : a * b = 0) (hac : a * c = 0) (hbc : b * c = 0) :
    ∀ i l, i ≠ l → Emat a b c i l = 0 := by
  have h1 := mul_eq_zero.mp hab
  have h2 := mul_eq_zero.mp hac
  have h3 := mul_eq_zero.mp hbc
  intro i l hil
  fin_cases i <;> fin_cases l <;>
    first
    | exact absurd rfl hil
    | (rcases h1 with h | h <;> rcases h2 with h' | h' <;> rcases h3 with h'' | h'' <;>
        simp [Emat, h, h', h''])

lemma Emat_diag_ne {a b c : ℂ} (hn : a * star a + b * star b + c * star c = 1)
    (hab : a * b = 0) (hac : a * c = 0) (hbc : b * c = 0) :
    ∀ i k, i ≠ k → Emat a b c i i ≠ Emat a b c k k := by
  have hAB : a * star a * (b * star b) = 0 := by linear_combination (star a * star b) * hab
  have hAC : a * star a * (c * star c) = 0 := by linear_combination (star a * star c) * hac
  have hBC : b * star b * (c * star c) = 0 := by linear_combination (star b * star c) * hbc
  have hAA : a * star a * (a * star a) = a * star a := by
    linear_combination (a * star a) * hn - hAB - hAC
  have hBB : b * star b * (b * star b) = b * star b := by
    linear_combination (b * star b) * hn - hAB - hBC
  have hCC : c * star c * (c * star c) = c * star c := by
    linear_combination (c * star c) * hn - hAC - hBC
  have e01 : Emat a b c 0 0 ≠ Emat a b c 1 1 := by
    rw [Emat_00, Emat_11]
    intro h
    have hC : c * star c = 1 / 3 := by linear_combination (1 / 3) * hn - (1 / 3) * h
    rw [hC] at hCC
    norm_num at hCC
  have e02 : Emat a b c 0 0 ≠ Emat a b c 2 2 := by
    rw [Emat_00, Emat_22]
    intro h
    have hA : a * star a = 1 / 3 := by linear_combination (1 / 3) * hn + (1 / 3) * h
    rw [hA] at hAA
    norm_num at hAA
  have e12 : Emat a b c 1 1 ≠ Emat a b c 2 2 := by
    rw [Emat_11, Emat_22]
    intro h
    have hB : b * star b = 1 / 3 := by linear_combination (1 / 3) * hn - (1 / 3) * h
    rw [hB] at hBB
    norm_num at hBB
  intro i k hik
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hik
    | exact e01 | exact e02 | exact e12 | exact e01.symm | exact e02.symm | exact e12.symm

theorem uniqueUpToMonomial_H₀ : UniqueUpToMonomial H₀ := by
  intro U hU V hV H hH hlu
  have hUU' := unitary_conj_mul hU
  have hVV := unitary_mul_conj hV
  have hVV' := unitary_conj_mul hV
  set W : M3 := Uᴴ with hW
  have hHeq : H = lu 1 Vᴴ (lu W 1 H₀) := by
    rw [lu_lu, Matrix.one_mul, Matrix.mul_one, ← hlu, lu_lu, hUU', hVV', lu_one]
  let G : Fin 3 → M3 := fun a => Emat (W a 0) (W a 1) (W a 2)
  -- The blocks are simultaneously diagonalised by `V`.
  have hdiag : ∀ a, ∃ δ : Fin 3 → ℂ, Vᴴ * G a * V = diagonal δ := by
    intro a
    refine ⟨fun b => (Vᴴ * G a * V) b b, ?_⟩
    ext b b'
    by_cases h : b = b'
    · subst h; simp
    · rw [diagonal_apply_ne _ h]
      have := hH.2 a b b' h
      rw [hHeq, lu_one_left_apply, block_lu_H₀, conjTranspose_conjTranspose] at this
      exact this
  choose δ hδ using hdiag
  have hGV : ∀ a, G a = V * diagonal (δ a) * Vᴴ := by
    intro a
    rw [← hδ a]
    calc G a = (V * Vᴴ) * G a * (V * Vᴴ) := by rw [hVV]; simp
      _ = V * (Vᴴ * G a * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have hprod : ∀ x y : Fin 3 → ℂ,
      V * diagonal x * Vᴴ * (V * diagonal y * Vᴴ) = V * diagonal (fun i => x i * y i) * Vᴴ := by
    intro x y
    calc V * diagonal x * Vᴴ * (V * diagonal y * Vᴴ)
        = V * diagonal x * (Vᴴ * V) * diagonal y * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => x i * y i) * Vᴴ := by
        rw [hVV', Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]
  have hcomm : ∀ a a', G a * G a' = G a' * G a := by
    intro a a'
    rw [hGV a, hGV a', hprod, hprod]
    have : (fun i => δ a i * δ a' i) = fun i => δ a' i * δ a i := funext fun i => mul_comm _ _
    rw [this]
  -- The rows of `W` are orthonormal.
  have hWW : W * Wᴴ = 1 := by rw [hW, conjTranspose_conjTranspose]; exact hUU'
  have hnorm : ∀ r, W r 0 * star (W r 0) + W r 1 * star (W r 1) + W r 2 * star (W r 2) = 1 := by
    intro r
    have := congrFun (congrFun hWW r) r
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Matrix.one_apply_eq]
      using this
  have horth : ∀ r s, r ≠ s →
      star (W r 0) * W s 0 + star (W r 1) * W s 1 + star (W r 2) * W s 2 = 0 := by
    intro r s h
    have := congrFun (congrFun hWW s) r
    simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.one_apply_ne h.symm] at this
    linear_combination this
  have hsucc : ∀ r : Fin 3, r ≠ r + 1 := by decide
  have hrow : ∀ r, W r 0 * W r 1 = 0 ∧ W r 0 * W r 2 = 0 ∧ W r 1 * W r 2 = 0 := fun r =>
    row_core (hnorm r) (hnorm (r + 1)) (horth r (r + 1) (hsucc r)) (hcomm r (r + 1))
  refine ⟨rows_of_cols hU ?_, rows_of_cols hV ?_⟩
  · intro j
    obtain ⟨h1, h2, h3⟩ := hrow j
    have t : ∀ i k, W j i * W j k = 0 → U i j * U k j = 0 := by
      intro i k h
      have := congrArg star h
      simpa [hW, conjTranspose_apply] using this
    exact fun i k h => pair_of_three (x := fun i => U i j) (t 0 1 h1) (t 0 2 h2) (t 1 2 h3) i k h
  · obtain ⟨h1, h2, h3⟩ := hrow 0
    have hoff : ∀ i l, i ≠ l → G 0 i l = 0 := Emat_off h1 h2 h3
    have hne : ∀ i k, i ≠ k → G 0 i i ≠ G 0 k k := Emat_diag_ne (hnorm 0) h1 h2 h3
    have hEV : G 0 * V = V * diagonal (δ 0) := by
      rw [hGV 0, Matrix.mul_assoc, hVV', Matrix.mul_one]
    have key : ∀ i j, (G 0 i i - δ 0 j) * V i j = 0 := by
      intro i j
      have := congrFun (congrFun hEV i) j
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hl => by
        rw [hoff i l hl.symm, zero_mul]) (by simp), mul_diagonal] at this
      linear_combination this
    intro j i k hik
    by_contra hne0
    have hi : V i j ≠ 0 := left_ne_zero_of_mul hne0
    have hk : V k j ≠ 0 := right_ne_zero_of_mul hne0
    have e1 : G 0 i i = δ 0 j := by
      rcases mul_eq_zero.mp (key i j) with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hi
    have e2 : G 0 k k = δ 0 j := by
      rcases mul_eq_zero.mp (key k j) with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hk
    exact hne i k hik (e1.trans e2.symm)

end KingMatysiak
