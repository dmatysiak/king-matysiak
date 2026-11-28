import Mathlib

/-!
# The real core of Lemma 7

Let `u` and `v` be orthonormal vectors of `ℂ³`, with `A k = |u k|²`, `D k = |v k|²` and
`p, q, r` the (real) products `conj (m j) * m k` for `m k = conj (u k) * v k`. The equations
below are what the vanishing of the commutator of the two diagonal blocks gives in these
quantities. They force `u` to have a single nonzero entry.
-/

namespace KingMatysiak

theorem real_core {A0 A1 A2 D0 D1 D2 p q r : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hA : A0 + A1 + A2 = 1) (hD : D0 + D1 + D2 = 1)
    (s0 : A0 * D0 + p + q = 0) (s1 : p + A1 * D1 + r = 0) (s2 : q + r + A2 * D2 = 0)
    (hp : p ^ 2 = A0 * D0 * (A1 * D1)) (hq : q ^ 2 = A0 * D0 * (A2 * D2))
    (hr : r ^ 2 = A1 * D1 * (A2 * D2))
    (Ia : A0 * r = A2 * p) (Ib : A1 * q = A2 * p)
    (Ia' : D0 * r = D2 * p) (Ib' : D1 * q = D2 * p)
    (R1 : (1 - 3 * A2) * q = A0 * A2 * (1 - 3 * D2))
    (R2 : (3 * A0 - 1) * r = A1 * A2 * (3 * D0 - 1))
    (R3 : (1 - 3 * A1) * p = A0 * A1 * (1 - 3 * D1)) :
    A0 * A1 = 0 ∧ A0 * A2 = 0 ∧ A1 * A2 = 0 := by
  have sq0 : ∀ {x : ℝ}, x ^ 2 = 0 → x = 0 := fun h => pow_eq_zero_iff (two_ne_zero) |>.mp h
  -- If one entry vanishes, so does one of the other two.
  have c2 : A2 = 0 → A0 * A1 = 0 := by
    intro h2
    have hq0 : q = 0 := sq0 (by rw [hq, h2]; ring)
    have hr0 : r = 0 := sq0 (by rw [hr, h2]; ring)
    rw [hq0] at s0
    rw [hr0] at s1 Ia'
    by_cases hD2' : D2 = 0
    · have hD0v : D0 = A1 := by nlinarith
      have hD1v : D1 = A0 := by linarith
      have hpv : p = -(A0 * A1) := by rw [hD0v] at s0; linarith
      rw [hpv, hD1v] at R3
      linear_combination R3 - 3 * A0 * A1 * (by linarith : A0 + A1 = 1)
    · have hp0 : p = 0 := by
        rcases mul_eq_zero.mp (by linarith : D2 * p = 0) with h | h
        · exact absurd h hD2'
        · exact h
      rw [hp0] at s1 R3
      rcases mul_eq_zero.mp (by linarith : A1 * D1 = 0) with h | h
      · rw [h]; ring
      · rw [h] at R3; linarith
  have c0 : A0 = 0 → A1 * A2 = 0 := by
    intro h0
    have hp0 : p = 0 := sq0 (by rw [hp, h0]; ring)
    have hq0 : q = 0 := sq0 (by rw [hq, h0]; ring)
    rw [hp0] at s1 Ia'
    rw [hq0] at s2
    rw [h0] at R2
    by_cases hD0' : D0 = 0
    · have hD1v : D1 = A2 := by nlinarith
      have hrv : r = -(A1 * A2) := by rw [hD1v] at s1; linarith
      rw [hrv, hD0'] at R2
      linarith
    · have hr0 : r = 0 := by
        rcases mul_eq_zero.mp (by linarith : D0 * r = 0) with h | h
        · exact absurd h hD0'
        · exact h
      rw [hr0] at s1 s2 R2
      rcases mul_eq_zero.mp (by linarith : A1 * D1 = 0) with h | h
      · rw [h]; ring
      · rcases mul_eq_zero.mp (by linarith : A2 * D2 = 0) with h' | h'
        · rw [h']; ring
        · have : D0 = 1 := by linarith
          rw [this] at R2; linarith
  have c1 : A1 = 0 → A0 * A2 = 0 := by
    intro h1
    have hp0 : p = 0 := sq0 (by rw [hp, h1]; ring)
    have hr0 : r = 0 := sq0 (by rw [hr, h1]; ring)
    rw [hp0] at s0 Ib'
    rw [hr0] at s2
    by_cases hD1' : D1 = 0
    · have hD0v : D0 = A2 := by nlinarith
      have hD2v : D2 = A0 := by linarith
      have hqv : q = -(A0 * A2) := by rw [hD0v] at s0; linarith
      rw [hqv, hD2v] at R1
      linear_combination R1 - 3 * A0 * A2 * (by linarith : A0 + A2 = 1)
    · have hq0 : q = 0 := by
        rcases mul_eq_zero.mp (by linarith : D1 * q = 0) with h | h
        · exact absurd h hD1'
        · exact h
      rw [hq0] at s0 s2 R1
      rcases mul_eq_zero.mp (by linarith : A0 * D0 = 0) with h | h
      · rw [h]; ring
      · rcases mul_eq_zero.mp (by linarith : A2 * D2 = 0) with h' | h'
        · rw [h']; ring
        · rw [h'] at R1; linarith
  -- Some entry vanishes.
  have cT : A0 * A1 * A2 = 0 := by
    by_contra hT
    have hA0' : A0 ≠ 0 := fun h => hT (by rw [h]; ring)
    have hA1' : A1 ≠ 0 := fun h => hT (by rw [h]; ring)
    have hA2' : A2 ≠ 0 := fun h => hT (by rw [h]; ring)
    have pA0 := lt_of_le_of_ne hA0 (Ne.symm hA0')
    have pA1 := lt_of_le_of_ne hA1 (Ne.symm hA1')
    have pA2 := lt_of_le_of_ne hA2 (Ne.symm hA2')
    have k : A0 * A1 * A2 + 2 * (A2 * p) = 0 := by
      linear_combination (A1 * A2) * s0 + (A0 * A2) * s1 + (A0 * A1) * s2 - (A2 + A0) * Ib
        - (A2 + A1) * Ia - (A0 * A1 * A2) * hD - (2 * A2 * p) * hA
    have e0 : A0 * A1 * A2 * (2 * D0 - (1 - A0)) = 0 := by
      linear_combination 2 * (A1 * A2) * s0 - 2 * A2 * Ib - (A1 + A2) * k + A0 * A1 * A2 * hA
    have e1 : A0 * A1 * A2 * (2 * D1 - (1 - A1)) = 0 := by
      linear_combination 2 * (A0 * A2) * s1 - 2 * A2 * Ia - (A0 + A2) * k + A0 * A1 * A2 * hA
    have e2 : A0 * A1 * A2 * (2 * D2 - (1 - A2)) = 0 := by
      linear_combination 2 * (A0 * A1) * s2 - 2 * A0 * Ib - 2 * A1 * Ia - (A0 + A1) * k
        + A0 * A1 * A2 * hA
    have d0 : 2 * D0 = 1 - A0 := by
      rcases mul_eq_zero.mp e0 with h | h
      · exact absurd h hT
      · linarith
    have d1 : 2 * D1 = 1 - A1 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hT
      · linarith
    have d2 : 2 * D2 = 1 - A2 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h hT
      · linarith
    have pD0 : 0 < D0 := by linarith
    have pD1 : 0 < D1 := by linarith
    have pD2 : 0 < D2 := by linarith
    have hT' : D0 * D1 * D2 ≠ 0 := by positivity
    have k' : D0 * D1 * D2 + 2 * (D2 * p) = 0 := by
      linear_combination (D1 * D2) * s0 + (D0 * D2) * s1 + (D0 * D1) * s2 - (D2 + D0) * Ib'
        - (D2 + D1) * Ia' - (D0 * D1 * D2) * hA - (2 * D2 * p) * hD
    have e0' : D0 * D1 * D2 * (2 * A0 - (1 - D0)) = 0 := by
      linear_combination 2 * (D1 * D2) * s0 - 2 * D2 * Ib' - (D1 + D2) * k' + D0 * D1 * D2 * hD
    have e1' : D0 * D1 * D2 * (2 * A1 - (1 - D1)) = 0 := by
      linear_combination 2 * (D0 * D2) * s1 - 2 * D2 * Ia' - (D0 + D2) * k' + D0 * D1 * D2 * hD
    have a0 : 2 * A0 = 1 - D0 := by
      rcases mul_eq_zero.mp e0' with h | h
      · exact absurd h hT'
      · linarith
    have a1 : 2 * A1 = 1 - D1 := by
      rcases mul_eq_zero.mp e1' with h | h
      · exact absurd h hT'
      · linarith
    have vA0 : A0 = 1 / 3 := by linarith
    have vA1 : A1 = 1 / 3 := by linarith
    have vA2 : A2 = 1 / 3 := by linarith
    have vD0 : D0 = 1 / 3 := by linarith
    have vD1 : D1 = 1 / 3 := by linarith
    rw [vA0, vA1, vA2] at k
    have vp : p = -1 / 18 := by linarith
    rw [vp, vA0, vA1, vD0, vD1] at hp
    norm_num at hp
  rcases mul_eq_zero.mp cT with h | h
  · rcases mul_eq_zero.mp h with h0 | h1
    · exact ⟨by rw [h0]; ring, by rw [h0]; ring, c0 h0⟩
    · exact ⟨by rw [h1]; ring, c1 h1, by rw [h1]; ring⟩
  · exact ⟨c2 h, by rw [h]; ring, by rw [h]; ring⟩

end KingMatysiak
