import OMAStatements.S_mo_325948
import Mathlib

namespace OMA.Helpers

theorem mo325948_endDeriv_symm {S V : Type} [CommRing S] [AddCommGroup V]
    (g : V →+ V →+ S) (C : V →+ V) (δ : V → S → S) (D : V →+ V →+ V)
    (hsym : ∀ x y, g x y = g y x) (hC : ∀ x y, g (C x) y = g x (C y))
    (hDm : ∀ x y z, δ x (g y z) = g (D x y) z + g y (D x z)) (x y z : V) :
    g (D x (C y) - C (D x y)) z = g (D x (C z) - C (D x z)) y := by
  have h1 := hDm x (C y) z
  have h2 := hDm x y (C z)
  rw [hC y z] at h1
  have e1 : g (C (D x y)) z = g (D x y) (C z) := hC _ _
  have e2 : g (C (D x z)) y = g (C y) (D x z) := (hC _ _).trans (hsym _ _)
  have e3 : g (D x (C z)) y = g y (D x (C z)) := hsym _ _
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [e1, e2, e3]
  linear_combination h2 - h1

theorem mo325948_twist {S V : Type} [CommRing S] [AddCommGroup V]
    (g : V →+ V →+ S) (C : V →+ V) (δ : V → S → S) (D E : V →+ V →+ V)
    (hsym : ∀ x y, g x y = g y x) (hC : ∀ x y, g (C x) y = g x (C y))
    (hDm : ∀ x y z, δ x (g y z) = g (D x y) z + g y (D x z))
    (hEm : ∀ x y z, δ x (g y (C z)) = g (E x y) (C z) + g y (C (E x z))) (x y z : V) :
    g (C (E x y - D x y)) z + g (C (E x z - D x z)) y = g (D x (C z) - C (D x z)) y := by
  have h1 := hEm x y z
  have h2 := hDm x y (C z)
  have e1 : g (C (E x y)) z = g (E x y) (C z) := hC _ _
  have e2 : g (C (D x y)) z = g (D x y) (C z) := hC _ _
  have e3 : g (C (E x z)) y = g y (C (E x z)) := hsym _ _
  have e4 : g (D x (C z)) y = g y (D x (C z)) := hsym _ _
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [e1, e2, e3, e4]
  linear_combination h2 - h1

theorem mo325948_diff_symm {V : Type} [AddCommGroup V] (br : V → V → V) (D E : V →+ V →+ V)
    (hD : ∀ x y, D x y - D y x = br x y) (hE : ∀ x y, E x y - E y x = br x y) (x y : V) :
    E x y - D x y = E y x - D y x := by
  have h1 : E x y = br x y + E y x := sub_eq_iff_eq_add.mp (hE x y)
  have h2 : D x y = br x y + D y x := sub_eq_iff_eq_add.mp (hD x y)
  rw [h1, h2]
  abel

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E hsym hC hD hE hDm hEm
  dsimp only
  refine ⟨fun x y z => ?_, fun x y z w => ?_⟩
  · simp only [OMA.S_mo_325948.endDeriv, AddMonoidHom.sub_apply]
    have hT := OMA.Helpers.mo325948_twist g C δ D E hsym hC hDm hEm
    have hQ := OMA.Helpers.mo325948_endDeriv_symm g C δ D hsym hC hDm
    have hS := OMA.Helpers.mo325948_diff_symm br D E hD hE
    have hTs : ∀ a b c : V, g (C (E a b - D a b)) c = g (C (E b a - D b a)) c := by
      intro a b c
      rw [hS a b]
    linear_combination hT x y z + hT y x z - hT z x y - hQ x y z - hQ y x z + hQ z x y
      - hTs y x z + hTs z x y + hTs z y x
  · simp only [OMA.S_mo_325948.curvature, ← hD x y, AddMonoidHom.sub_apply,
      AddMonoidHom.add_apply, map_sub, map_add]
    ring
