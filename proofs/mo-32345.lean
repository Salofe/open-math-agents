import OMAStatements.S_mo_32345
import Mathlib

/-! Proof of mo-32345: the lower restricted isometry bound on the difference of two
k-sparse vectors gives the recovery estimate; two equal profile columns make the
unit vectors at c and d indistinguishable. -/

namespace OMA.Helpers

theorem mo32345_sense_sub {V F : Type} {C : Finset (Finset V)}
    (profile : Finset V → OMA.S_mo_32345.E F) (x y : OMA.S_mo_32345.E C) :
    OMA.S_mo_32345.sense (C := C) profile (x - y) =
      OMA.S_mo_32345.sense profile x - OMA.S_mo_32345.sense profile y := by
  unfold OMA.S_mo_32345.sense
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem mo32345_sparse_sub {I : Type} {k : ℕ} (x y : OMA.S_mo_32345.E I)
    (hx : OMA.S_mo_32345.Sparse k x) (hy : OMA.S_mo_32345.Sparse k y) :
    OMA.S_mo_32345.Sparse (2 * k) (x - y) := by
  classical
  obtain ⟨s, hs, hs0⟩ := hx
  obtain ⟨u, hu, hu0⟩ := hy
  refine ⟨s ∪ u, ?_, ?_⟩
  · calc (s ∪ u).card ≤ s.card + u.card := Finset.card_union_le _ _
      _ ≤ 2 * k := by omega
  · intro i hi
    rw [Finset.mem_union, not_or] at hi
    simp [hs0 i hi.1, hu0 i hi.2]

theorem mo32345_sense_unit {V F : Type} {C : Finset (Finset V)} [DecidableEq C]
    (profile : Finset V → OMA.S_mo_32345.E F) (c : C) :
    OMA.S_mo_32345.sense (C := C) profile (WithLp.toLp 2 (Pi.single c (1:ℝ))) =
      profile c.val := by
  unfold OMA.S_mo_32345.sense
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem mo32345_sparse_unit {I : Type} [DecidableEq I] (c : I) :
    OMA.S_mo_32345.Sparse 1 (WithLp.toLp 2 (Pi.single c (1:ℝ)) : OMA.S_mo_32345.E I) := by
  refine ⟨{c}, by simp, ?_⟩
  intro i hi
  rw [Finset.mem_singleton] at hi
  simp [hi]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_32345.main := by
  intro V F T _ _ C profile
  refine ⟨?_, ?_⟩
  · intro k a ha hrip x est data ε hx hest hdat hmin t
    have h1 := hrip t (est t - x t) (OMA.Helpers.mo32345_sparse_sub _ _ (hest t) (hx t))
    rw [OMA.Helpers.mo32345_sense_sub] at h1
    have h2 := hmin t (x t) (hx t)
    have h3 := hdat t
    have h4 : ‖OMA.S_mo_32345.sense (profile t) (est t) -
        OMA.S_mo_32345.sense (profile t) (x t)‖ ≤ 2 * ε t := by
      rw [← dist_eq_norm]
      calc dist (OMA.S_mo_32345.sense (profile t) (est t)) (OMA.S_mo_32345.sense (profile t) (x t))
          ≤ dist (OMA.S_mo_32345.sense (profile t) (est t)) (data t) +
              dist (data t) (OMA.S_mo_32345.sense (profile t) (x t)) := dist_triangle _ _ _
        _ ≤ ε t + ε t := by rw [dist_comm (data t)]; linarith
        _ = 2 * ε t := by ring
    rw [dist_eq_norm, le_div_iff₀ ha]
    linarith [mul_comm a ‖est t - x t‖]
  · intro t c d hcd hprof hex
    classical
    obtain ⟨decode, hdec⟩ := hex
    have hc := hdec _ (OMA.Helpers.mo32345_sparse_unit c)
    have hd := hdec _ (OMA.Helpers.mo32345_sparse_unit d)
    rw [OMA.Helpers.mo32345_sense_unit] at hc hd
    rw [hprof] at hc
    have hcd' := hc.symm.trans hd
    have h' := congrArg (fun z : OMA.S_mo_32345.E C => z.ofLp c) hcd'
    simp [hcd] at h'
