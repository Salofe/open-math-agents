import OMAStatements.S_mo_310493
import Mathlib

namespace OMA.Helpers

open scoped BigOperators Matrix
open OMA.S_mo_310493

lemma mo310493_hw_ne_zero (t : ℝ) : halfWeight t ≠ 0 := Complex.exp_ne_zero _

lemma mo310493_hw_sq (t : ℝ) : halfWeight t ^ 2 = eigenvalue t := by
  unfold halfWeight eigenvalue
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma mo310493_supertrace {n : ℕ} (t : Fin n → ℝ) (s : Bool) :
    spinSupertrace t s =
      (if s then -1 else 1) * ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) := by
  unfold spinSupertrace
  congr 1
  symm
  calc ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j))
      = ∏ j, ∑ b : Bool,
          (if b = true then -halfWeight (t j) else (halfWeight (t j))⁻¹) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [Fintype.sum_bool]
        simp only [if_true, Bool.false_eq_true, if_false]
        ring
    _ = _ := Fintype.prod_sum _

lemma mo310493_det {n : ℕ} (t : Fin n → ℝ) :
    (1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det
      = ∏ j, (2 - 2 * Real.cos (t j)) := by
  have h1 : (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
      = Matrix.blockDiagonal (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Matrix.blockDiagonal_one.symm
  rw [h1, ← Matrix.blockDiagonal_sub, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Matrix.det_fin_two]
  simp [rotationPlane]
  nlinarith [Real.sin_sq_add_cos_sq (t j)]

lemma mo310493_cos_cast (t : ℝ) :
    ((2 - 2 * Real.cos t : ℝ) : ℂ) = 2 - halfWeight t ^ 2 - (halfWeight t ^ 2)⁻¹ := by
  rw [mo310493_hw_sq]
  push_cast
  rw [Complex.two_cos, eigenvalue, neg_mul, Complex.exp_neg]
  ring

lemma mo310493_factor (t : ℝ) (ht : eigenvalue t ≠ 1) :
    ((halfWeight t)⁻¹ - halfWeight t) / ((2 - 2 * Real.cos t : ℝ) : ℂ)
      = halfWeight t / (eigenvalue t - 1) := by
  rw [mo310493_cos_cast, ← mo310493_hw_sq]
  rw [← mo310493_hw_sq] at ht
  have h0 := mo310493_hw_ne_zero t
  set h := halfWeight t
  have hs : h ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have e1 : 2 - h ^ 2 - (h ^ 2)⁻¹ = -(h ^ 2 - 1) ^ 2 / h ^ 2 := by
    field_simp
    ring
  have e2 : h⁻¹ - h = -(h ^ 2 - 1) / h := by
    field_simp
    ring
  rw [e1, e2]
  field_simp

lemma mo310493_sign_prod (k : ℕ) (s : Bool) (x y : Fin (k + 1) → ℂ) :
    ∏ j, (if s && (j == 0) then -x j else x j) / y j
      = (if s then -1 else 1) * ∏ j, x j / y j := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => x j / y j)]
  cases s <;> simp [Fin.succ_ne_zero, neg_div]

theorem mo310493_main : ∀ (k : ℕ) (t : Fin (k+1) → ℝ) (s : Bool), (∀ j, eigenvalue (t j) ≠ 1) →
    ∃ μ : Fin (k+1) → ℂ, (∀ j, μ j = if s && (j == 0) then -halfWeight (t j) else halfWeight (t j))
      ∧ (∀ j, μ j ^ 2 = eigenvalue (t j)) ∧
      spinSupertrace t s / ((1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det : ℝ)
        = ∏ j, μ j / (eigenvalue (t j) - 1) := by
  intro k t s ht
  refine ⟨fun j => if s && (j == 0) then -halfWeight (t j) else halfWeight (t j),
    fun j => rfl, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> simp [mo310493_hw_sq]
  · rw [mo310493_sign_prod, mo310493_supertrace, mo310493_det, Complex.ofReal_prod,
      mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl (fun j _ => mo310493_factor (t j) (ht j))

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_310493.main := OMA.Helpers.mo310493_main
