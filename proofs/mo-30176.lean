import OMAStatements.S_mo_30176
import Mathlib

namespace OMA.Helpers

/-- Under the commutator bracket (rationals as a Lie ring) every bracket vanishes. -/
theorem mo30176_rat_bracket_zero (x y : ℚ) :
    @Bracket.bracket ℚ ℚ (@LieRing.toBracket ℚ LieRing.ofAssociativeRing) x y = 0 := by
  show x * y - y * x = 0
  rw [mul_comm, sub_self]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  obtain ⟨U, _, _, _, i, _, hU⟩ := h ℚ (LinearMap.mul ℚ ℚ)
    (fun x y => by simp [mul_comm])
    (fun x hx => by simpa using hx 1)
    (fun x y z => by simp [mo30176_rat_bracket_zero])
  obtain ⟨p, hmonic, hp⟩ := IsIntegral.of_finite ℚ (i 1)
  have hroot : ∀ c : ℚ, p.eval c = 0 := by
    intro c
    obtain ⟨g, hg, _⟩ := hU ℚ (c • LinearMap.id)
      (fun x y => by simp [mo30176_rat_bracket_zero, mul_comm])
    have h1 : g (i 1) = c := by simpa using hg 1
    have hpU : Polynomial.aeval (i 1) p = 0 := by
      rw [Polynomial.aeval_def]
      exact hp
    have h2 := Polynomial.aeval_algHom_apply g (i 1) p
    rw [h1, hpU, map_zero] at h2
    simpa [Polynomial.coe_aeval_eq_eval] using h2
  have hzero : p = 0 := Polynomial.funext (fun c => by simp [hroot c])
  exact hmonic.ne_zero hzero
