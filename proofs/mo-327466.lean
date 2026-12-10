import OMAStatements.S_mo_327466
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_327466

universe u₁ v₁

theorem mo327466_tree_sub {A : Type u₁} (G : Set A)
    (R : (n : ℕ) → (Fin n → A) → A → Prop) (C : Set A) (hG : G ⊆ C)
    (hC : ∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C) :
    ∀ {a : A}, ProofTree G R a → a ∈ C := by
  intro a t
  induction t with
  | ax h => exact hG h
  | step hr _ ih => exact hC _ _ _ hr ih

theorem mo327466_part1 {A : Type u₁} (G : Set A)
    (R : (n : ℕ) → (Fin n → A) → A → Prop) (a : A) :
    Nonempty (ProofTree G R a) ↔
      ∀ C : Set A, G ⊆ C → (∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C) → a ∈ C := by
  constructor
  · rintro ⟨t⟩ C hG hC
    exact mo327466_tree_sub G R C hG hC t
  · intro h
    refine h {x | Nonempty (ProofTree G R x)} (fun x hx => ⟨ProofTree.ax hx⟩) ?_
    intro n p b hr hp
    exact ⟨ProofTree.step hr (fun i => (hp i).some)⟩

theorem mo327466_expr_tree {A : Type u₁} (G : Set A) {Op : Type v₁} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) (e : DefExpr G Op arity) :
    Nonempty (ProofTree G (OperationRule act) (e.value act)) := by
  induction e with
  | primitive x => exact ⟨ProofTree.ax x.2⟩
  | apply o es ih =>
    exact ⟨ProofTree.step (OperationRule.intro o (fun i => (es i).value act))
      (fun i => (ih i).some)⟩

theorem mo327466_tree_expr {A : Type u₁} (G : Set A) {Op : Type v₁} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) {a : A}
    (t : ProofTree G (OperationRule act) a) :
    ∃ e : DefExpr G Op arity, e.value act = a := by
  induction t with
  | ax h => exact ⟨DefExpr.primitive ⟨_, h⟩, rfl⟩
  | step hr _ ih =>
    cases hr with
    | intro o p =>
      choose es hes using ih
      refine ⟨DefExpr.apply o es, ?_⟩
      show act o (fun i => (es i).value act) = act o p
      congr 1
      funext i
      exact hes i

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  refine ⟨fun G R a => OMA.Helpers.mo327466_part1 G R a, ?_⟩
  intro A G Op arity act a
  constructor
  · rintro ⟨e, rfl⟩
    exact OMA.Helpers.mo327466_expr_tree G act e
  · rintro ⟨t⟩
    exact OMA.Helpers.mo327466_tree_expr G act t
