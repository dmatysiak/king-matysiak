import KingMatysiak.RealCore

/-!
# Commuting diagonal blocks force a monomial row

For a unit vector `u = (a, b, c)`, `Emat a b c` is the diagonal block `⟨u| H₀ |u⟩` of the base
point. If `v` is a unit vector orthogonal to `u` and the two blocks commute, then `u` has a single
nonzero entry. The commutator entries, multiplied by suitable monomials, become the equations of
`real_core`.
-/

open Matrix

namespace KingMatysiak

/-- The diagonal block of `(W ⊗ 1) H₀ (W ⊗ 1)†` belonging to a row `(a, b, c)` of `W`. -/
def Emat (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a * star a - c * star c, 2 * star a * c, star b * c;
     2 * a * star c, c * star c - b * star b, Complex.I * a * star b;
     b * star c, -Complex.I * star a * b, b * star b - a * star a]

section entries
variable (a b c : ℂ)
lemma Emat_00 : Emat a b c 0 0 = a * star a - c * star c := rfl
lemma Emat_01 : Emat a b c 0 1 = 2 * star a * c := rfl
lemma Emat_02 : Emat a b c 0 2 = star b * c := rfl
lemma Emat_10 : Emat a b c 1 0 = 2 * a * star c := rfl
lemma Emat_11 : Emat a b c 1 1 = c * star c - b * star b := rfl
lemma Emat_12 : Emat a b c 1 2 = Complex.I * a * star b := rfl
lemma Emat_20 : Emat a b c 2 0 = b * star c := rfl
lemma Emat_21 : Emat a b c 2 1 = -Complex.I * star a * b := rfl
lemma Emat_22 : Emat a b c 2 2 = b * star b - a * star a := rfl
end entries

lemma re_im_split {X Y : ℝ} (h : (X : ℂ) + Complex.I * (Y : ℂ) = 0) : X = 0 ∧ Y = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

theorem row_core {a b c d e f : ℂ}
    (hu : a * star a + b * star b + c * star c = 1)
    (hv : d * star d + e * star e + f * star f = 1)
    (ho : star a * d + star b * e + star c * f = 0)
    (hS : Emat a b c * Emat d e f = Emat d e f * Emat a b c) :
    a * b = 0 ∧ a * c = 0 ∧ b * c = 0 := by
  have ho' : a * star d + b * star e + c * star f = 0 := by
    have h := congrArg star ho
    simp only [star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  have ent : ∀ i j, (Emat a b c * Emat d e f) i j = (Emat d e f * Emat a b c) i j :=
    fun i j => congrFun (congrFun hS i) j
  have h00 := ent 0 0
  have h01 := ent 0 1
  have h02 := ent 0 2
  have h12 := ent 1 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Emat_00, Emat_01, Emat_02, Emat_10, Emat_11,
    Emat_12, Emat_20, Emat_21, Emat_22] at h00 h01 h02 h12
  -- The vectors `(conj (u k) * v k)` and its conjugate are parallel.
  have par01 : a * star d * (star b * e) = star a * d * (b * star e) := by
    linear_combination (1 / 3) * h00 + (4 / 3) * (a * star d) * ho - (4 / 3) * (star a * d) * ho'
      + (1 / 3) * (b * star e) * ho - (1 / 3) * (star b * e) * ho'
  have par02 : a * star d * (star c * f) = star a * d * (c * star f) := by
    linear_combination (a * star d) * ho - (star a * d) * ho' - par01
  have par12 : b * star e * (star c * f) = star b * e * (c * star f) := by
    linear_combination (b * star e) * ho - (star b * e) * ho' + par01
  -- Real quantities.
  set A0 := Complex.normSq a with hA0
  set A1 := Complex.normSq b with hA1
  set A2 := Complex.normSq c with hA2
  set D0 := Complex.normSq d with hD0
  set D1 := Complex.normSq e with hD1
  set D2 := Complex.normSq f with hD2
  have cA0 : (A0 : ℂ) = a * star a := (Complex.mul_conj a).symm
  have cA1 : (A1 : ℂ) = b * star b := (Complex.mul_conj b).symm
  have cA2 : (A2 : ℂ) = c * star c := (Complex.mul_conj c).symm
  have cD0 : (D0 : ℂ) = d * star d := (Complex.mul_conj d).symm
  have cD1 : (D1 : ℂ) = e * star e := (Complex.mul_conj e).symm
  have cD2 : (D2 : ℂ) = f * star f := (Complex.mul_conj f).symm
  set p := (a * star d * (star b * e)).re with hp
  set q := (a * star d * (star c * f)).re with hq
  set r := (b * star e * (star c * f)).re with hr
  have cp : (p : ℂ) = a * star d * (star b * e) := by
    apply Complex.conj_eq_iff_re.mp
    change star (a * star d * (star b * e)) = _
    simp only [star_mul', star_star]
    linear_combination -par01
  have cq : (q : ℂ) = a * star d * (star c * f) := by
    apply Complex.conj_eq_iff_re.mp
    change star (a * star d * (star c * f)) = _
    simp only [star_mul', star_star]
    linear_combination -par02
  have cr : (r : ℂ) = b * star e * (star c * f) := by
    apply Complex.conj_eq_iff_re.mp
    change star (b * star e * (star c * f)) = _
    simp only [star_mul', star_star]
    linear_combination -par12
  have sA : A0 + A1 + A2 = 1 := Complex.ofReal_injective (by
    push_cast; simp only [cA0, cA1, cA2]; linear_combination hu)
  have sD : D0 + D1 + D2 = 1 := Complex.ofReal_injective (by
    push_cast; simp only [cD0, cD1, cD2]; linear_combination hv)
  have s0 : A0 * D0 + p + q = 0 := Complex.ofReal_injective (by
    push_cast; simp only [cA0, cD0, cp, cq]; linear_combination (a * star d) * ho)
  have s1 : p + A1 * D1 + r = 0 := Complex.ofReal_injective (by
    push_cast; simp only [cA1, cD1, cp, cr]; linear_combination (b * star e) * ho + par01)
  have s2 : q + r + A2 * D2 = 0 := Complex.ofReal_injective (by
    push_cast; simp only [cA2, cD2, cq, cr]; linear_combination (star c * f) * ho')
  have sp : p ^ 2 = A0 * D0 * (A1 * D1) := Complex.ofReal_injective (by
    push_cast; simp only [cA0, cD0, cA1, cD1, cp]
    linear_combination (a * star d * (star b * e)) * par01)
  have sq : q ^ 2 = A0 * D0 * (A2 * D2) := Complex.ofReal_injective (by
    push_cast; simp only [cA0, cD0, cA2, cD2, cq]
    linear_combination (a * star d * (star c * f)) * par02)
  have sr : r ^ 2 = A1 * D1 * (A2 * D2) := Complex.ofReal_injective (by
    push_cast; simp only [cA1, cD1, cA2, cD2, cr]
    linear_combination (b * star e * (star c * f)) * par12)
  -- The commutator entries in the invariants.
  have E1 : ((-2 * A0 * A2 * (D0 + D1 - 2 * D2) + 2 * q * (A0 + A1 - 2 * A2) : ℝ) : ℂ)
      + Complex.I * ((A0 * r - A2 * p : ℝ) : ℂ) = 0 := by
    push_cast; simp only [cA0, cA1, cA2, cD0, cD1, cD2, cp, cq, cr]
    linear_combination (a * star c) * h01
  have E2 : ((2 * D0 * D2 * (A0 + A1 - 2 * A2) - 2 * q * (D0 + D1 - 2 * D2) : ℝ) : ℂ)
      + Complex.I * ((-(D0 * r) + D2 * p : ℝ) : ℂ) = 0 := by
    push_cast; simp only [cA0, cA1, cA2, cD0, cD1, cD2, cp, cq, cr]
    linear_combination (d * star f) * h01 - Complex.I * (d * star d) * par12
      - (2 * (d * star d) + 2 * (e * star e) - 4 * (f * star f)) * par02
      + Complex.I * (f * star f) * par01
  have E3 : ((r * (2 * A0 - A1 - A2) - A1 * A2 * (2 * D0 - D1 - D2) : ℝ) : ℂ)
      + Complex.I * ((2 * (A2 * p - A1 * q) : ℝ) : ℂ) = 0 := by
    push_cast; simp only [cA0, cA1, cA2, cD0, cD1, cD2, cp, cq, cr]
    linear_combination (b * star c) * h02 + 2 * Complex.I * (c * star c) * par01
  have E4 : ((D1 * D2 * (2 * A0 - A1 - A2) - r * (2 * D0 - D1 - D2) : ℝ) : ℂ)
      + Complex.I * ((2 * (D1 * q - D2 * p) : ℝ) : ℂ) = 0 := by
    push_cast; simp only [cA0, cA1, cA2, cD0, cD1, cD2, cp, cq, cr]
    linear_combination (e * star f) * h02
      - (2 * (d * star d) - e * star e - f * star f) * par12
      + 2 * Complex.I * (e * star e) * par02
  have E5 : ((2 * A0 * r - 2 * A1 * q : ℝ) : ℂ)
      + Complex.I * ((-(A0 * A1 * (D0 - 2 * D1 + D2)) + p * (A0 - 2 * A1 + A2) : ℝ) : ℂ) = 0 := by
    push_cast; simp only [cA0, cA1, cA2, cD0, cD1, cD2, cp, cq, cr]
    linear_combination (b * star a) * h12
      + Complex.I * (a * star a - 2 * (b * star b) + c * star c) * par01
      - 2 * (b * star b) * par02
  obtain ⟨X1, Y1⟩ := re_im_split E1
  obtain ⟨_, Y2⟩ := re_im_split E2
  obtain ⟨X3, Y3⟩ := re_im_split E3
  obtain ⟨_, Y4⟩ := re_im_split E4
  obtain ⟨_, Y5⟩ := re_im_split E5
  obtain ⟨h1, h2, h3⟩ := real_core (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
    (Complex.normSq_nonneg c) (Complex.normSq_nonneg d) (Complex.normSq_nonneg e)
    (Complex.normSq_nonneg f) sA sD s0 s1 s2 sp sq sr
    (by linear_combination Y1) (by linear_combination (-1 / 2) * Y3)
    (by linear_combination -Y2) (by linear_combination (1 / 2) * Y4)
    (by linear_combination (1 / 2) * X1 + (A0 * A2) * sD - q * sA)
    (by linear_combination X3 + r * sA - (A1 * A2) * sD)
    (by linear_combination Y5 + (A0 * A1) * sD - p * sA)
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.normSq_eq_zero.mp <;> rw [Complex.normSq_mul]
  · exact h1
  · exact h2
  · exact h3

end KingMatysiak
