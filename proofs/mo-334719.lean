import OMAStatements.S_mo_334719
import Mathlib

/-! Two bases of ℝⁿ span the same lattice iff they differ by a matrix in GL_n(ℤ). -/

namespace OMA.Helpers

open OMA.S_mo_334719

lemma mo334719_cast_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    ((Int.castRingHom ℝ).mapMatrix M).mulVec (fun i => (z i : ℝ)) =
      fun i => ((M.mulVec z) i : ℝ) := by
  ext i
  have h := RingHom.map_mulVec (Int.castRingHom ℝ) M z i
  simp only [eq_intCast] at h
  rw [h]
  rfl

lemma mo334719_sub_of_eq {n : ℕ} (A B : Mat n ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : B = A * (Int.castRingHom ℝ).mapMatrix M) : lattice B ⊆ lattice A := by
  rintro x ⟨z, rfl⟩
  refine ⟨M.mulVec z, ?_⟩
  simp only
  rw [h, ← Matrix.mulVec_mulVec, mo334719_cast_mulVec]

lemma mo334719_eq_of_sub {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, B = A * (Int.castRingHom ℝ).mapMatrix M := by
  have hcol : ∀ j : Fin n, ∃ z : Fin n → ℤ,
      A.mulVec (fun i => (z i : ℝ)) = B.mulVec (fun i => ((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℝ)) := by
    intro j
    exact h ⟨Pi.single j 1, rfl⟩
  choose z hz using hcol
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have hzj := congrFun (hz j) i
  have e1 : (fun k => ((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℝ)) = Pi.single j (1 : ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [e1, Matrix.mulVec_single_one] at hzj
  rw [Matrix.mul_apply]
  simp only [Matrix.col_apply] at hzj
  rw [← hzj]
  simp [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem mo334719_main : ∀ (n : ℕ) (A B : (Mat n ℝ)ˣ),
    lattice A.val = lattice B.val ↔ ∃ U : (Mat n ℤ)ˣ,
      B.val = A.val * (Int.castRingHom ℝ).mapMatrix U.val := by
  intro n A B
  constructor
  · intro hAB
    obtain ⟨V, hV⟩ := mo334719_eq_of_sub A.val B.val hAB.symm.subset
    obtain ⟨W, hW⟩ := mo334719_eq_of_sub B.val A.val hAB.subset
    have hA : A.val * (Int.castRingHom ℝ).mapMatrix (V * W) = A.val * 1 := by
      rw [map_mul, ← mul_assoc, ← hV, ← hW, mul_one]
    have hc : (Int.castRingHom ℝ).mapMatrix (V * W) = (Int.castRingHom ℝ).mapMatrix 1 := by
      rw [map_one]
      have := congrArg (fun X => (A⁻¹ : (Mat n ℝ)ˣ).val * X) hA
      simpa [← mul_assoc] using this
    have hVW : V * W = 1 := by
      have hinj : Function.Injective (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.castRingHom ℝ)) :=
        Matrix.map_injective (Int.cast_injective)
      exact hinj hc
    have hWV : W * V = 1 := mul_eq_one_comm.1 hVW
    exact ⟨⟨V, W, hVW, hWV⟩, hV⟩
  · rintro ⟨U, hU⟩
    apply Set.Subset.antisymm
    · apply mo334719_sub_of_eq B.val A.val (U⁻¹ : (Mat n ℤ)ˣ).val
      rw [hU, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · exact mo334719_sub_of_eq A.val B.val U.val hU

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_334719.main := OMA.Helpers.mo334719_main
