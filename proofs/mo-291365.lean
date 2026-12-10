import OMAStatements.S_mo_291365
import Mathlib

namespace OMA.Helpers

open Filter Topology Set

theorem mo291365_slope_iff (φ : ℝ → ℝ) (c a : ℝ) (hd : DifferentiableAt ℝ φ 0)
    (hsub : ∀ t : ℝ, φ 0 + t * c ≤ φ t) :
    (∃ t : ℝ, 0 < t ∧ φ t < φ 0 + t * a) ↔ c < a := by
  have hder : HasDerivAt φ c 0 := by
    have h1 := hd.hasDerivAt
    have hmin : IsLocalMin (fun t => φ t - t * c) 0 := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      have := hsub t
      simp only [zero_mul, sub_zero]
      linarith
    have h2 : HasDerivAt (fun t => φ t - t * c) (deriv φ 0 - 1 * c) 0 :=
      h1.sub ((hasDerivAt_id 0).mul_const c)
    have h3 := hmin.hasDerivAt_eq_zero h2
    have : deriv φ 0 = c := by linarith
    rw [← this]; exact h1
  constructor
  · rintro ⟨t, ht, hlt⟩
    have := hsub t
    have h4 : t * c < t * a := by linarith
    exact lt_of_mul_lt_mul_left h4 ht.le
  · intro hca
    have hT := hder.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (φ (0 + t) - φ 0) < a :=
      hT.eventually (gt_mem_nhds hca)
    have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, h1, h2⟩ := (hev.and hpos).exists
    refine ⟨t, h2, ?_⟩
    rw [zero_add, smul_eq_mul] at h1
    have h5 : t⁻¹ * (φ t - φ 0) * t < a * t := mul_lt_mul_of_pos_right h1 h2
    rw [mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one] at h5
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_291365.main := by
  intro X _ _ _ p _hp J hsub hsmooth
  have key : ∀ (x h : X) (a : ℝ),
      (∃ t : ℝ, 0 < t ∧ OMA.S_mo_291365.energy p (x + t • h) <
        OMA.S_mo_291365.energy p x + t * a) ↔ J x h < a := by
    intro x h a
    have := OMA.Helpers.mo291365_slope_iff (fun t : ℝ => OMA.S_mo_291365.energy p (x + t • h))
      (J x h) a (hsmooth x h) (fun t => by
        have h0 := hsub x (x + t • h)
        simp only [add_sub_cancel_left, map_smul, smul_eq_mul] at h0
        simpa using h0)
    simpa using this
  have hset : ∀ (h : X) (a : ℝ), {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
      OMA.S_mo_291365.energy p ((toWeakSpace ℝ X).symm w + t • h) <
        OMA.S_mo_291365.energy p ((toWeakSpace ℝ X).symm w) + t * a} =
      (fun w : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm w) h) ⁻¹' Set.Iio a := by
    intro h a
    ext w
    exact key _ h a
  constructor
  · intro hc h a
    rw [hset]
    exact isOpen_Iio.preimage (hc h)
  · intro ho h
    rw [continuous_iff_lower_upperSemicontinuous]
    constructor
    · rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro b
      have e : (fun w : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm w) h) ⁻¹' Set.Ioi b =
          (fun w : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm w) (-h)) ⁻¹' Set.Iio (-b) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, map_neg, neg_lt_neg_iff]
      rw [e, ← hset]
      exact ho (-h) (-b)
    · rw [upperSemicontinuous_iff_isOpen_preimage]
      intro b
      rw [← hset]
      exact ho h b
