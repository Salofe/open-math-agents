import OMAStatements.S_mo_368654
import Mathlib

namespace OMA.Helpers

open Set OMA.S_mo_368654

universe u v w

section TopPart

variable {G : Type*} {I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem mo368654_hom_ext {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    (s : I → G) (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (f g : G →* H) (hf : Continuous f) (hg : Continuous g) (h : ∀ i, f (s i) = g (s i)) :
    f = g := by
  have hle : (Subgroup.closure (range s)).topologicalClosure ≤ MonoidHom.eqLocus f g := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    · exact isClosed_eq hf hg
  rw [hs] at hle
  ext x
  exact hle (Subgroup.mem_top x)

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem mo368654_pair_mem (s : I → G) (A : I → H) (i : I) :
    (s i, A i) ∈ closedGraph s A :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)

theorem mo368654_graph_mem (s : I → G) (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) (g : G) :
    (g, ρ g) ∈ closedGraph s (fun i => ρ (s i)) := by
  let φ : G →* G × H := MonoidHom.prod (MonoidHom.id G) ρ
  have hφ : Continuous φ := continuous_id.prodMk hρ
  have hle : (Subgroup.closure (range s)).topologicalClosure ≤
      (closedGraph s (fun i => ρ (s i))).comap φ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact mo368654_pair_mem s (fun i => ρ (s i)) i
    · exact (Subgroup.isClosed_topologicalClosure _).preimage hφ
  rw [hs] at hle
  exact hle (Subgroup.mem_top g)

theorem mo368654_graph_sub [T2Space H] (s : I → G) (ρ : G →* H) (hρ : Continuous ρ)
    (x : G × H) (hx : x ∈ closedGraph s (fun i => ρ (s i))) : ρ x.1 = x.2 := by
  have hle : closedGraph s (fun i => ρ (s i)) ≤
      MonoidHom.eqLocus (ρ.comp (MonoidHom.fst G H)) (MonoidHom.snd G H) := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rfl
    · exact isClosed_eq (hρ.comp continuous_fst) continuous_snd
  exact hle hx

theorem mo368654_isHomeomorph [T2Space H] (s : I → G)
    (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) : IsHomeomorph (first s (fun i => ρ (s i))) := by
  rw [isHomeomorph_iff_exists_inverse]
  refine ⟨?_, fun g => ⟨(g, ρ g), mo368654_graph_mem s hs ρ hρ g⟩, ?_, ?_, ?_⟩
  · exact continuous_fst.comp continuous_subtype_val
  · intro x
    apply Subtype.ext
    exact Prod.ext rfl (mo368654_graph_sub s ρ hρ x.1 x.2)
  · intro g
    rfl
  · exact (continuous_id.prodMk hρ).subtype_mk _

noncomputable def mo368654_rep (s : I → G) (A : I → H) (hA : IsHomeomorph (first s A)) : G →* H :=
  (second s A).comp (MulEquiv.ofBijective (first s A) hA.bijective).symm.toMonoidHom

theorem mo368654_rep_apply (s : I → G) (A : I → H) (hA : IsHomeomorph (first s A)) (i : I) :
    mo368654_rep s A hA (s i) = A i := by
  have h : (MulEquiv.ofBijective (first s A) hA.bijective).symm (s i) =
      ⟨(s i, A i), mo368654_pair_mem s A i⟩ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  show second s A ((MulEquiv.ofBijective (first s A) hA.bijective).symm (s i)) = A i
  rw [h]
  rfl

theorem mo368654_rep_cont (s : I → G) (A : I → H) (hA : IsHomeomorph (first s A)) :
    Continuous (mo368654_rep s A hA) := by
  have e : (fun y => (MulEquiv.ofBijective (first s A) hA.bijective).symm y) =
      (IsHomeomorph.homeomorph _ hA).symm := by
    funext y
    apply hA.injective
    have h1 : first s A ((MulEquiv.ofBijective (first s A) hA.bijective).symm y) = y :=
      (MulEquiv.ofBijective (first s A) hA.bijective).apply_symm_apply y
    have h2 : first s A ((IsHomeomorph.homeomorph _ hA).symm y) = y :=
      (IsHomeomorph.homeomorph _ hA).apply_symm_apply y
    exact h1.trans h2.symm
  have hc : Continuous (fun y => (MulEquiv.ofBijective (first s A) hA.bijective).symm y) := by
    rw [e]
    exact (IsHomeomorph.homeomorph _ hA).symm.continuous
  exact (continuous_snd.comp continuous_subtype_val).comp hc

end TopPart

theorem mo368654_part1 :
    (∀ (G : Type u) (I : Type v) (k : Type w) [Group G] [TopologicalSpace G]
        [IsTopologicalGroup G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
        (n : ℕ) (s : I → G) (p : I → Polynomial k),
        (Subgroup.closure (range s)).topologicalClosure = ⊤ →
        (∃ e : Reps n s p ≃ Tuples n s p, ∀ ρ i, (e ρ).val i = ρ.val (s i)) ∧
        (∀ (ρ τ : Reps n s p) (U : MatrixUnits n k),
           (∀ g, U*ρ.val g*U⁻¹=τ.val g) ↔ (∀ i, U*ρ.val (s i)*U⁻¹=τ.val (s i)))) := by
  intro G I k _ _ _ _ _ _ _ n s p hs
  let F : Reps n s p → Tuples n s p := fun ρ =>
    ⟨fun i => ρ.1 (s i), fun i => ρ.2.2 i, mo368654_isHomeomorph s hs ρ.1 ρ.2.1⟩
  let Gi : Tuples n s p → Reps n s p := fun A =>
    ⟨mo368654_rep s A.1 A.2.2, mo368654_rep_cont s A.1 A.2.2,
      fun i => by rw [mo368654_rep_apply]; exact A.2.1 i⟩
  refine ⟨⟨{ toFun := F, invFun := Gi, left_inv := ?_, right_inv := ?_ }, fun ρ i => rfl⟩, ?_⟩
  · intro ρ
    apply Subtype.ext
    exact mo368654_hom_ext s hs _ _ (mo368654_rep_cont s (F ρ).1 (F ρ).2.2) ρ.2.1
      (fun i => mo368654_rep_apply s (F ρ).1 (F ρ).2.2 i)
  · intro A
    apply Subtype.ext
    funext i
    exact mo368654_rep_apply s A.1 A.2.2 i
  intro ρ τ U
  constructor
  · intro h i
    exact h (s i)
  · intro h g
    have hc : Continuous (fun x => U * ρ.val x * U⁻¹) :=
      (continuous_const.mul ρ.2.1).mul continuous_const
    have := mo368654_hom_ext s hs ((MulAut.conj U).toMonoidHom.comp ρ.val) τ.val hc τ.2.1 h
    exact DFunLike.congr_fun this g

theorem mo368654_part2 :
    (∀ (k : Type w) [Field k] (d r n : ℕ) (R : Fin r → FreeGroup (Fin d)) (p : Fin d → Polynomial k),
        (∃ ρ : WordGroup R →* MatrixUnits n k, ∀ i, (ρ (generator R i)).val.charpoly=p i) ↔
        ∃ A : Fin d → MatrixUnits n k, (∀ i, (A i).val.charpoly=p i) ∧ ∀ j, FreeGroup.lift A (R j)=1) := by
  intro k _ d r n R p
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun i => ρ (generator R i), hρ, fun j => ?_⟩
    have e : FreeGroup.lift (fun i => ρ (generator R i)) =
        ρ.comp (QuotientGroup.mk' (Subgroup.normalClosure (Set.range R))) := by
      apply FreeGroup.ext_hom
      intro a
      rw [FreeGroup.lift_apply_of]
      rfl
    rw [e, MonoidHom.comp_apply]
    have hm : QuotientGroup.mk' (Subgroup.normalClosure (Set.range R)) (R j) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨j, rfl⟩
    rw [hm, map_one]
  · rintro ⟨A, hA, hR⟩
    have hle : Subgroup.normalClosure (Set.range R) ≤ (FreeGroup.lift A).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨j, rfl⟩
      exact MonoidHom.mem_ker.mpr (hR j)
    refine ⟨QuotientGroup.lift _ (FreeGroup.lift A) hle, fun i => ?_⟩
    have : QuotientGroup.lift _ (FreeGroup.lift A) hle (generator R i) = A i := by
      show QuotientGroup.lift _ (FreeGroup.lift A) hle (QuotientGroup.mk (FreeGroup.of i)) = A i
      rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of]
    rw [this]
    exact hA i

def mo368654_matA : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def mo368654_matB (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, 1 - t ^ 2; 1, -t]

theorem mo368654_matA_sq : mo368654_matA * mo368654_matA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mo368654_matA, Matrix.mul_apply, Fin.sum_univ_two]

theorem mo368654_matB_sq (t : ℂ) : mo368654_matB t * mo368654_matB t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mo368654_matB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def mo368654_unitA : MatrixUnits 2 ℂ :=
  ⟨mo368654_matA, mo368654_matA, mo368654_matA_sq, mo368654_matA_sq⟩

def mo368654_unitB (t : ℂ) : MatrixUnits 2 ℂ :=
  ⟨mo368654_matB t, mo368654_matB t, mo368654_matB_sq t, mo368654_matB_sq t⟩

noncomputable def mo368654_fam (t : ℂ) : FreeGroup Bool →* MatrixUnits 2 ℂ :=
  FreeGroup.lift (fun i : Bool => if i then mo368654_unitA else mo368654_unitB t)

theorem mo368654_charA : mo368654_matA.charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly_fin_two]
  simp [mo368654_matA, Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_neg]

theorem mo368654_charB (t : ℂ) : (mo368654_matB t).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly_fin_two]
  have h1 : (mo368654_matB t).trace = 0 := by
    simp [mo368654_matB, Matrix.trace_fin_two]
  have h2 : (mo368654_matB t).det = -1 := by
    simp [mo368654_matB, Matrix.det_fin_two]
    ring
  rw [h1, h2, map_zero, zero_mul, sub_zero, map_neg, map_one, ← sub_eq_add_neg]

theorem mo368654_trace (t : ℂ) : (mo368654_matA * mo368654_matB t).trace = 2 * t := by
  simp [mo368654_matA, mo368654_matB, Matrix.trace_fin_two]
  ring

theorem mo368654_part3 :
    (∃ f : ℂ → FreeGroup Bool →* OMA.S_mo_368654.MatrixUnits 2 ℂ,
      (∀ t i, ((f t (FreeGroup.of i)).val).charpoly = Polynomial.X^2-1) ∧
      ∀ s t (U : OMA.S_mo_368654.MatrixUnits 2 ℂ),
        (∀ i, U*f s (FreeGroup.of i)*U⁻¹=f t (FreeGroup.of i)) → s=t) := by
  refine ⟨mo368654_fam, fun t i => ?_, fun s t U h => ?_⟩
  · cases i
    · simp only [mo368654_fam, FreeGroup.lift_apply_of]
      exact mo368654_charB t
    · simp only [mo368654_fam, FreeGroup.lift_apply_of]
      exact mo368654_charA
  · have h1 := h true
    have h2 := h false
    simp only [mo368654_fam, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hprod : U * (mo368654_unitA * mo368654_unitB s) * U⁻¹ =
        mo368654_unitA * mo368654_unitB t := by
      calc U * (mo368654_unitA * mo368654_unitB s) * U⁻¹
          = (U * mo368654_unitA * U⁻¹) * (U * mo368654_unitB s * U⁻¹) := by group
        _ = mo368654_unitA * mo368654_unitB t := by rw [h1, h2]
    have hv := congrArg (fun u : MatrixUnits 2 ℂ => (u.val).trace) hprod
    simp only [Units.val_mul] at hv
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hv
    have e1 : (mo368654_unitA.val * (mo368654_unitB s).val).trace = 2 * s := mo368654_trace s
    have e2 : (mo368654_unitA.val * (mo368654_unitB t).val).trace = 2 * t := mo368654_trace t
    have : (2 : ℂ) * s = 2 * t := by rw [← e1, ← e2]; exact hv
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2ne this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_368654.main :=
  ⟨OMA.Helpers.mo368654_part1, OMA.Helpers.mo368654_part2, OMA.Helpers.mo368654_part3⟩
