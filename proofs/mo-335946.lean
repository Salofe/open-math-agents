import OMAStatements.S_mo_335946
import Mathlib


namespace OMA.Helpers
open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_335946
universe v

/-- Transport of a chart along the inverse of a natural isomorphism. -/
def mo335946TransChart {G H : PSh.{v}} (e : G ≅ H) (A : Chart G) : Chart H where
  mem S z := A.mem S (e.inv.app (op S) z)
  restrict {S T} f {z} hz := by
    rw [NatTrans.naturality_apply]
    exact A.restrict f hz

lemma mo335946_inv_map {G H : PSh.{v}} (e : G ≅ H) {S T : Scheme.{v}} (f : T ⟶ S)
    (z : H.obj (op S)) :
    e.inv.app (op T) (H.map f.op z) = G.map f.op (e.inv.app (op S) z) :=
  NatTrans.naturality_apply e.inv f.op z

lemma mo335946_cover {G H : PSh.{v}} (e : G ≅ H) {ι : Type} (A : ι → Chart G)
    (hA : OpenCover A) : OpenCover (fun i => mo335946TransChart e (A i)) := by
  intro S z
  obtain ⟨U, hU1, hU2⟩ := hA S (e.inv.app (op S) z)
  refine ⟨U, hU1, fun i T f => ?_⟩
  change (A i).mem T (e.inv.app (op T) (H.map f.op z)) ↔ _
  rw [mo335946_inv_map]
  exact hU2 i T f

/-- The isomorphism between the chart subfunctors induced by e. -/
def mo335946ChartIso {G H : PSh.{v}} (e : G ≅ H) (A : Chart G) :
    A.functor ≅ (mo335946TransChart e A).functor where
  hom :=
    { app := fun S => TypeCat.ofHom fun x =>
        ⟨e.hom.app S x.val, by
          change A.mem S.unop (e.inv.app (op S.unop) (e.hom.app S x.val))
          simpa using x.2⟩
      naturality := by
        intro S T f
        ext x
        apply Subtype.ext
        change e.hom.app T (G.map f x.val) = H.map f (e.hom.app S x.val)
        exact NatTrans.naturality_apply e.hom f x.val }
  inv :=
    { app := fun S => TypeCat.ofHom fun y => ⟨e.inv.app S y.val, y.2⟩
      naturality := by
        intro S T f
        ext y
        apply Subtype.ext
        change e.inv.app T (H.map f y.val) = G.map f (e.inv.app S y.val)
        exact NatTrans.naturality_apply e.inv f y.val }
  hom_inv_id := by
    ext S x
    apply Subtype.ext
    change e.inv.app S (e.hom.app S x.val) = x.val
    simp
  inv_hom_id := by
    ext S y
    apply Subtype.ext
    change e.hom.app S (e.inv.app S y.val) = y.val
    simp

end OMA.Helpers

open AlgebraicGeometry CategoryTheory Opposite OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  refine ⟨fun i => mo335946TransChart e (A i), mo335946_cover e A hA,
    fun i S z => Iff.rfl, fun i => ⟨mo335946ChartIso e (A i), fun S x => rfl⟩⟩
