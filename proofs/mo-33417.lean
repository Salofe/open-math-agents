import OMAStatements.S_mo_33417
import Mathlib

namespace OMA.Helpers

open PowerSeries OMA.S_mo_33417

lemma mo33417_X_mem_conv : (X : PowerSeries ℂ) ∈ conv := by
  apply Subring.subset_closure
  refine ⟨1, one_pos, ?_⟩
  refine (hasSum_single 1 (fun n hn => ?_)).summable
  simp [coeff_X, hn]

noncomputable def mo33417x : A :=
  ⟨((X : PowerSeries ℂ), 0), mo33417_X_mem_conv, conv.zero_mem, by simp⟩

noncomputable def mo33417y : A :=
  ⟨(0, (X : PowerSeries ℂ)), conv.zero_mem, mo33417_X_mem_conv, by simp⟩

end OMA.Helpers

open OMA.Helpers PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_33417.main := by
  refine ⟨mo33417x, mo33417y, rfl, rfl, mo33417x + mo33417y, ?_,
    Submodule.Quotient.mk (mo33417y, 0), ?_, ?_⟩
  · intro b hb
    have h := congrArg Subtype.val hb
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [mo33417x, mo33417y, X_ne_zero] at h1 h2
    exact Subtype.ext (Prod.ext h1 h2)
  · intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    have h1 := congrArg (fun p => (Prod.fst p).val) hc
    have h2 := congrArg (fun p => (Prod.snd p).val) hc
    simp [mo33417x, mo33417y] at h1 h2
    have e1 : (c.val.1 : PowerSeries ℂ) * X = 0 := congrArg Prod.fst h2
    have e2 : (c.val.2 : PowerSeries ℂ) * X = X := congrArg Prod.snd h1
    have f1 : c.val.1 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact absurd h X_ne_zero
    have f2 : c.val.2 = 1 := by
      have : (c.val.2 - 1) * X = 0 := by rw [sub_mul, e2, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h X_ne_zero
    have hcc := c.prop.2.2
    rw [f1, f2] at hcc
    simp at hcc
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨mo33417y, ?_⟩
    ext <;> simp [mo33417x, mo33417y]
