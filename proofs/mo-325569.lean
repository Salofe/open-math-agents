import OMAStatements.S_mo_325569
import Mathlib

/-! Proof for mo-325569: the four pseudocone lifting conditions are equivalent to 2-filteredness.
For the cells test map, compose a coequalizing arrow for the two parallel 2-cells with arrows that
make the whiskered 2-cell invertible, then use it as the leg isomorphism of the pseudocone. -/

universe u

namespace OMA.Helpers

open CategoryTheory Bicategory OMA.S_mo_325569


theorem mo325569_cell_iso {C : Type u} [Bicategory.{u,u} C] (hF : TwoFiltered C)
    {a b : C} (f g : a ⟶ b) (α β : f ⟶ g) :
    ∃ (z : C) (q : b ⟶ z), IsIso (α ▷ q) ∧ α ▷ q = β ▷ q := by
  obtain ⟨-, -, h2, h3⟩ := hF
  obtain ⟨z1, q1, ⟨θ⟩⟩ := h2 a b f g
  obtain ⟨z2, q2, e2⟩ := h3 a z1 (f ≫ q1) (g ≫ q1) (α ▷ q1) θ.hom
  have hiso : IsIso (α ▷ (q1 ≫ q2)) := by
    rw [whiskerRight_comp, e2]
    infer_instance
  obtain ⟨z3, q3, e3⟩ := h3 a z2 (f ≫ (q1 ≫ q2)) (g ≫ (q1 ≫ q2)) (α ▷ (q1 ≫ q2)) (β ▷ (q1 ≫ q2))
  refine ⟨z3, (q1 ≫ q2) ≫ q3, ?_, ?_⟩
  · rw [whiskerRight_comp]
    infer_instance
  · rw [whiskerRight_comp α (q1 ≫ q2) q3, whiskerRight_comp β (q1 ≫ q2) q3, e3]

theorem mo325569_forward {C : Type u} [Bicategory.{u,u} C] (hF : TwoFiltered C) :
    ∀ s : Shape, Function.Surjective (restrict C s) := by
  have hF' := hF
  obtain ⟨⟨c⟩, h1, h2, h3⟩ := hF'
  intro s
  cases s
  · intro d
    exact ⟨⟨d, c⟩, rfl⟩
  · rintro ⟨a, b⟩
    obtain ⟨z, ⟨pq⟩⟩ := h1 a b
    exact ⟨⟨(a, b), ⟨z, pq⟩⟩, rfl⟩
  · rintro ⟨a, b, f, g⟩
    obtain ⟨z, q, ⟨θ⟩⟩ := h2 a b f g
    exact ⟨⟨⟨a, b, f, g⟩, ⟨z, g ≫ q, q, θ, Iso.refl _⟩⟩, rfl⟩
  · rintro ⟨a, b, f, g, α, β⟩
    obtain ⟨z, q, hi, he⟩ := mo325569_cell_iso hF f g α β
    refine ⟨⟨⟨a, b, f, g, α, β⟩, ⟨z, g ≫ q, q, asIso (α ▷ q), Iso.refl _, ⟨?_, ?_⟩⟩⟩, rfl⟩
    · simp
    · simp [he]

theorem mo325569_backward {C : Type u} [Bicategory.{u,u} C]
    (h : ∀ s : Shape, Function.Surjective (restrict C s)) : TwoFiltered C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨d, c⟩, -⟩ := h .empty PUnit.unit
    exact ⟨c⟩
  · intro a b
    obtain ⟨⟨d, c⟩, hd⟩ := h .objects (a, b)
    change d = (a, b) at hd
    subst hd
    obtain ⟨z, pq⟩ := c
    exact ⟨z, ⟨pq⟩⟩
  · intro a b f g
    obtain ⟨⟨d, c⟩, hd⟩ := h .arrows ⟨a, b, f, g⟩
    change d = ⟨a, b, f, g⟩ at hd
    subst hd
    obtain ⟨z, p, q, i, j⟩ := c
    exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
  · intro a b f g α β
    obtain ⟨⟨d, c⟩, hd⟩ := h .cells ⟨a, b, f, g, α, β⟩
    change d = ⟨a, b, f, g, α, β⟩ at hd
    subst hd
    obtain ⟨z, p, q, i, j, ⟨h1, h2⟩⟩ := c
    exact ⟨z, q, (cancel_mono j.hom).1 (h1.trans h2.symm)⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_325569.main := by
  intro C _ _
  exact ⟨OMA.Helpers.mo325569_forward, OMA.Helpers.mo325569_backward⟩
