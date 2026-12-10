import OMAStatements.S_mo_319950
import Mathlib

namespace OMA.Helpers

theorem kloosterman_fiber_shift_mo319950 {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] [Algebra K L] (ψ : AddChar K ℂ) (ν : Lˣ →* ℂˣ)
    (x : Lˣ) (u : Kˣ) :
    (∑ t : Lˣ, if Units.map (Algebra.norm K) t = Units.map (Algebra.norm K) x * u then
      ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) =
    (ν x : ℂ) * ∑ y : Lˣ, if Units.map (Algebra.norm K) y = u then
      ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) else 0 := by
  rw [← Equiv.sum_comp (Equiv.mulLeft x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj, Units.val_mul]
  split_ifs <;> ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  simp only [OMA.S_mo_319950.j, OMA.Helpers.kloosterman_fiber_shift_mo319950]
  have hx : (ν x : ℂ) ≠ 0 := (ν x).ne_zero
  calc (Fintype.card K : ℂ)⁻¹ * ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) *
        (ν y : ℂ) * f (Units.map (Algebra.norm K) y)
      = (Fintype.card K : ℂ)⁻¹ * ∑ y : Lˣ, ∑ u : Kˣ, (if Units.map (Algebra.norm K) y = u then
          ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) else 0) * f u := by
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_mul]
        field_simp
