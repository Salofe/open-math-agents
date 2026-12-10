import OMAStatements.S_mo_350885
import Mathlib

-- Disproof: for e(x,y) = (x, y*exp x), b = 1, c(u,v) = exp u the hypothesis holds,
-- but the chain rule adds the term b * d(det De), which is nonzero at the origin.

namespace OMA.Helpers

noncomputable def mo350885Homeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 * Real.exp p.1)
  invFun q := (q.1, q.2 * Real.exp (-q.1))
  left_inv p := by
    simp only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  right_inv q := by
    simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mo350885Homeo_coe :
    (⇑mo350885Homeo : ℝ × ℝ → ℝ × ℝ) = fun p => (p.1, p.2 * Real.exp p.1) := rfl

theorem mo350885Homeo_symm_coe :
    (⇑mo350885Homeo.symm : ℝ × ℝ → ℝ × ℝ) = fun q => (q.1, q.2 * Real.exp (-q.1)) := rfl

theorem mo350885_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 * Real.exp p.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          + Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p h1
  exact h1.prodMk (h2.mul h3)

theorem mo350885_hasFDerivAt_c (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.1)
      (Real.exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
  (Real.hasDerivAt_exp q.1).comp_hasFDerivAt q hasFDerivAt_fst

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  have hfd : ∀ p : ℝ × ℝ, fderiv ℝ (⇑mo350885Homeo.toOpenPartialHomeomorph) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          + Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    intro p
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, mo350885Homeo_coe]
    exact (mo350885_hasFDerivAt p).fderiv
  have harea : ∀ p : ℝ × ℝ,
      OMA.S_mo_350885.areaFactor (fderiv ℝ (⇑mo350885Homeo.toOpenPartialHomeomorph) p)
        = Real.exp p.1 := by
    intro p
    rw [hfd p]
    simp [OMA.S_mo_350885.areaFactor]
  have key := h mo350885Homeo.toOpenPartialHomeomorph (fun _ => 1) (fun q => Real.exp q.1)
    (by
      simp only [Homeomorph.toOpenPartialHomeomorph_apply, mo350885Homeo_coe]
      fun_prop)
    (by
      simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply, mo350885Homeo_symm_coe]
      fun_prop)
    (by fun_prop)
    (by fun_prop)
    (by
      intro p _
      rw [harea p]
      simp [mo350885Homeo_coe])
    (0, 0) (by simp)
  have k2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) key
  rw [hfd, (mo350885_hasFDerivAt_c _).fderiv] at k2
  simp at k2
