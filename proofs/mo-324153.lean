import OMAStatements.S_mo_324153
import Mathlib

namespace OMA.Helpers

/-- Raising the scaling identity at one coefficient to the power `2 d` gives an integer identity. -/
theorem mo324153_int_eq (p f m d n : ℕ) (hd : 0 < d) (a b : ℤ) (i : ℕ)
    (h : ((p : ℝ) ^ f) ^ ((n : ℝ) / 2) * (a : ℝ) =
      ((p : ℝ) ^ f) ^ ((m : ℝ) / d) * ((p : ℝ) ^ f) ^ i * (b : ℝ)) :
    ((p : ℤ) ^ f) ^ (n * d) * a ^ (2 * d) =
      ((p : ℤ) ^ f) ^ (2 * m) * ((p : ℤ) ^ f) ^ (i * (2 * d)) * b ^ (2 * d) := by
  have hq0 : (0 : ℝ) ≤ (p : ℝ) ^ f := by positivity
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 := congrArg (fun x : ℝ => x ^ (2 * d)) h
  simp only [mul_pow] at h2
  have e1 : (((p : ℝ) ^ f) ^ ((n : ℝ) / 2)) ^ (2 * d) = ((p : ℝ) ^ f) ^ (n * d) := by
    rw [← Real.rpow_mul_natCast hq0, ← Real.rpow_natCast ((p : ℝ) ^ f) (n * d)]
    congr 1
    push_cast
    ring
  have e2 : (((p : ℝ) ^ f) ^ ((m : ℝ) / d)) ^ (2 * d) = ((p : ℝ) ^ f) ^ (2 * m) := by
    rw [← Real.rpow_mul_natCast hq0, ← Real.rpow_natCast ((p : ℝ) ^ f) (2 * m)]
    congr 1
    push_cast
    field_simp
  rw [e1, e2, ← pow_mul ((p : ℝ) ^ f) i (2 * d)] at h2
  exact_mod_cast h2

/-- Valuation bookkeeping: the exponent attached to a nonzero coefficient. -/
theorem mo324153_val (p f m d : ℕ) (hp : p.Prime) (hf : 0 < f) (hd : 0 < d)
    (P Q : Polynomial ℤ) (i : ℕ)
    (hi : ((p : ℝ) ^ f) ^ ((P.natDegree : ℝ) / 2) * (P.coeff i : ℝ) =
      ((p : ℝ) ^ f) ^ ((m : ℝ) / d) * ((p : ℝ) ^ f) ^ i * (Q.coeff i : ℝ))
    (hPi : P.coeff i ≠ 0) :
    (P.natDegree : ℚ) / 2 - i + (padicValInt p (P.coeff i) : ℚ) / f =
      (m : ℚ) / d + (padicValInt p (Q.coeff i) : ℚ) / f := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hQi : Q.coeff i ≠ 0 := by
    intro h0
    rw [h0] at hi
    have hpos : (0 : ℝ) < ((p : ℝ) ^ f) ^ ((P.natDegree : ℝ) / 2) := by positivity
    have : (P.coeff i : ℝ) = 0 := by
      simp only [Int.cast_zero, mul_zero] at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact hPi (by exact_mod_cast this)
  have hint := mo324153_int_eq p f m d P.natDegree hd _ _ i hi
  have habs := congrArg Int.natAbs hint
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  have hA : (P.coeff i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hPi
  have hB : (Q.coeff i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hQi
  have hv := congrArg (padicValNat p) habs
  rw [padicValNat.mul (by positivity) (pow_ne_zero _ hA),
    padicValNat.mul (by positivity) (pow_ne_zero _ hB),
    padicValNat.mul (by positivity) (by positivity)] at hv
  simp only [padicValNat.pow, padicValNat_self, mul_one] at hv
  simp only [padicValInt]
  have hvq : ((P.natDegree * d * f + 2 * d * padicValNat p (P.coeff i).natAbs : ℕ) : ℚ) =
      ((2 * m * f + i * (2 * d) * f + 2 * d * padicValNat p (Q.coeff i).natAbs : ℕ) : ℚ) := by
    exact congrArg Nat.cast hv
  push_cast at hvq
  have hfq : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  linear_combination hvq

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hQ heq
  obtain ⟨i0, hi0⟩ := hQ
  have hQ0 : Q.coeff i0 ≠ 0 := by
    intro h0
    exact hi0 (by rw [h0]; exact dvd_zero _)
  have hP0 : P.coeff i0 ≠ 0 := by
    intro h0
    have hi := heq i0
    simp only at hi
    rw [h0] at hi
    simp only [Int.cast_zero, mul_zero] at hi
    have hpos : (0 : ℝ) < ((p : ℝ) ^ f) ^ ((m : ℝ) / d) * ((p : ℝ) ^ f) ^ i0 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      positivity
    have : (Q.coeff i0 : ℝ) = 0 := by
      rcases mul_eq_zero.mp hi.symm with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact hQ0 (by exact_mod_cast this)
  constructor
  · refine ⟨i0, hP0, ?_⟩
    have hi := heq i0
    simp only at hi
    rw [OMA.Helpers.mo324153_val p f m d hp hf hd P Q i0 hi hP0,
      padicValInt.eq_zero_of_not_dvd hi0]
    simp
  · rintro y ⟨i, hPi, rfl⟩
    have hi := heq i
    simp only at hi
    rw [OMA.Helpers.mo324153_val p f m d hp hf hd P Q i hi hPi]
    have : (0 : ℚ) ≤ (padicValInt p (Q.coeff i) : ℚ) / f := by positivity
    linarith
