import OMAStatements.S_mo_119009
import Mathlib

namespace OMA.Helpers

open PowerSeries Finset

theorem mo119009_split_even (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), f i =
      ∑ j ∈ range (n + 1), f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun j => f (2 * j)) (n + 1),
      sum_range_succ (fun j => f (2 * j + 1)) n]
    have e2 : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [e2]
    ring

theorem mo119009_Icc_one (f : ℕ → ℝ) (q : ℕ) :
    ∑ i ∈ Icc 1 q, f i = ∑ j ∈ range q, f (j + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem mo119009_peel4 (F : ℕ → ℝ) (p : ℕ) :
    ∑ j ∈ range (p + 3 + 1), F j =
      F 0 + ∑ j ∈ range (p + 1), F (j + 1) + F (p + 2) + F (p + 3) := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ']
  ring

theorem mo119009_peel3 (G : ℕ → ℝ) (p : ℕ) :
    ∑ j ∈ range (p + 3), G j = G 0 + ∑ j ∈ range (p + 1), G (j + 1) + G (p + 2) := by
  rw [sum_range_succ, sum_range_succ']
  ring

theorem mo119009_core (k : ℝ) (T : ℕ → ℝ) (h1 : T 1 = k / 2) (h2 : T 2 = -k / 32)
    (hrec : ∀ p : ℕ, 4 * k * ((p : ℝ) + 3) * T (p + 3) =
      -(k / 2) * T (p + 2) - ∑ j ∈ range (p + 1),
        (T (j + 1) + 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * T (j + 2)) * T (p + 2 - j))
    (n : ℕ) :
    ∑ j ∈ range (n + 1), (if j = 0 then 0 else T j) * (if n - j = 0 then 0 else T (n - j)) +
      ∑ j ∈ range n, (2 * (j : ℝ) + 2) * (2 * (n : ℝ) - 2 * j) *
        ((if j + 1 = 0 then 0 else T (j + 1)) * (if n - j = 0 then 0 else T (n - j)))
      = if n = 1 then k ^ 2 else 0 := by
  match n with
  | 0 => simp
  | 1 => simp [sum_range_succ, h1]; ring
  | 2 => simp [sum_range_succ, h1, h2]; ring
  | p + 3 =>
    rw [mo119009_peel4, mo119009_peel3]
    have hA : ∑ j ∈ range (p + 1),
        (if j + 1 = 0 then (0:ℝ) else T (j + 1)) *
          (if p + 3 - (j + 1) = 0 then 0 else T (p + 3 - (j + 1))) =
        ∑ j ∈ range (p + 1), T (j + 1) * T (p + 2 - j) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      rw [if_neg (by omega), if_neg (by omega), show p + 3 - (j + 1) = p + 2 - j by omega]
    have hB : ∑ j ∈ range (p + 1), (2 * (((j + 1 : ℕ)) : ℝ) + 2) *
          (2 * ((p + 3 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) *
          ((if j + 1 + 1 = 0 then (0:ℝ) else T (j + 1 + 1)) *
            (if p + 3 - (j + 1) = 0 then 0 else T (p + 3 - (j + 1)))) =
        ∑ j ∈ range (p + 1), 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * T (j + 2) * T (p + 2 - j) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      rw [if_neg (by omega), if_neg (by omega), show p + 3 - (j + 1) = p + 2 - j by omega]
      push_cast
      ring
    rw [hA, hB]
    have hS := hrec p
    have hsum : ∑ j ∈ range (p + 1),
        (T (j + 1) + 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * T (j + 2)) * T (p + 2 - j) =
        ∑ j ∈ range (p + 1), T (j + 1) * T (p + 2 - j) +
          ∑ j ∈ range (p + 1), 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * T (j + 2) * T (p + 2 - j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum] at hS
    simp only [show p + 3 - (p + 2) = 1 by omega, show p + 3 - (p + 3) = 0 by omega,
      show p + 3 - 0 = p + 3 by omega, show p + 2 + 1 = p + 3 by omega]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_true,
      show p + 3 ≠ 1 by omega, OfNat.ofNat_ne_zero, zero_add]
    push_cast
    rw [h1]
    linear_combination hS

end OMA.Helpers

open OMA.Helpers PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R hR2 hR4 hrec r hr
  have hodd : ∀ j, coeff (2 * j + 1) r = 0 := by
    intro j
    rw [hr, if_neg]
    rintro ⟨he, -⟩
    exact Nat.not_even_two_mul_add_one j he
  have heven : ∀ j, coeff (2 * j) r = if j = 0 then 0 else R (2 * j) := by
    intro j
    rw [hr]
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [if_pos ⟨even_two_mul j, by omega⟩, if_neg hj]
  have hcore : ∀ p : ℕ, 4 * k * ((p : ℝ) + 3) * R (2 * (p + 3)) =
      -(k / 2) * R (2 * (p + 2)) - ∑ j ∈ range (p + 1),
        (R (2 * (j + 1)) + 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * R (2 * (j + 2))) *
          R (2 * (p + 2 - j)) := by
    intro p
    by_cases hk : k = 0
    · subst hk
      have hz : ∀ j, R (2 * (j + 1)) = 0 := by
        intro j
        induction j with
        | zero => rw [hR2]; ring
        | succ j ih =>
          rcases j with _ | j
          · rw [hR4]; ring
          · have h := hrec (j + 3) (by omega)
            rw [show 2 * (j + 3) - 2 = 2 * (j + 1 + 1) by omega, ih] at h
            rw [show 2 * (j + 1 + 1 + 1) = 2 * (j + 3) by ring, h]
            simp
      have hz' : ∀ j ∈ range (p + 1), R (2 * (p + 2 - j)) = 0 := by
        intro j hj
        rw [mem_range] at hj
        rw [show p + 2 - j = (p + 1 - j) + 1 by omega, hz]
      rw [sum_eq_zero (fun j hj => by rw [hz' j hj, mul_zero])]
      ring
    · have h := hrec (p + 3) (by omega)
      rw [mo119009_Icc_one, show p + 3 - 2 = p + 1 by omega,
        show 2 * (p + 3) - 2 = 2 * (p + 2) by omega] at h
      have hS : ∑ j ∈ range (p + 1),
          (R (2 * (j + 1)) + 4 * (((j + 1 : ℕ) : ℝ) + 1) * (((p + 3 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) *
            R (2 * (j + 1) + 2)) * R (2 * (p + 3) - 2 * (j + 1)) =
          ∑ j ∈ range (p + 1),
            (R (2 * (j + 1)) + 4 * ((j : ℝ) + 2) * ((p : ℝ) + 2 - j) * R (2 * (j + 2))) *
              R (2 * (p + 2 - j)) := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [mem_range] at hj
        rw [show 2 * (j + 1) + 2 = 2 * (j + 2) by ring,
          show 2 * (p + 3) - 2 * (j + 1) = 2 * (p + 2 - j) by omega]
        push_cast
        ring
      rw [hS] at h
      rw [h]
      have hp : (p : ℝ) + 3 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hr]
    simp
  · ext m
    rw [map_add, pow_two, pow_two, coeff_mul, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← sum_add_distrib, coeff_C_mul_X_pow]
    simp only [coeff_derivative]
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [Nat.succ_eq_add_one, mo119009_split_even]
      calc _ = ∑ j ∈ range (n + 1), (if j = 0 then 0 else R (2 * j)) *
              (if n - j = 0 then 0 else R (2 * (n - j))) +
            ∑ j ∈ range n, (2 * (j : ℝ) + 2) * (2 * (n : ℝ) - 2 * j) *
              ((if j + 1 = 0 then 0 else R (2 * (j + 1))) *
                (if n - j = 0 then 0 else R (2 * (n - j)))) := by
            congr 1
            · refine sum_congr rfl (fun j hj => ?_)
              rw [mem_range] at hj
              rw [hodd, show 2 * n - 2 * j = 2 * (n - j) by omega, heven, heven]
              ring
            · refine sum_congr rfl (fun j hj => ?_)
              rw [mem_range] at hj
              rw [hodd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
                show 2 * n - (2 * j + 1) + 1 = 2 * (n - j) by omega, heven, heven,
                Nat.cast_sub (by omega)]
              push_cast
              ring
        _ = if n = 1 then k ^ 2 else 0 :=
            mo119009_core k (fun j => R (2 * j)) (by simpa using hR2) (by simpa using hR4) hcore n
        _ = if 2 * n = 2 then k ^ 2 else 0 := by
            by_cases hn : n = 1
            · rw [if_pos hn, if_pos (by omega)]
            · rw [if_neg hn, if_neg (by omega)]
    · rw [if_neg (by omega)]
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [hodd t, show 2 * n + 1 - 2 * t = 2 * (n - t) + 1 by omega, hodd]
        ring
      · rw [hodd t, show 2 * n + 1 - (2 * t + 1) + 1 = 2 * (n - t) + 1 by omega, hodd]
        ring
