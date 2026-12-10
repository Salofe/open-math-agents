import OMAStatements.S_mo_287690
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_287690

/-- Changing the measured function above a threshold does not affect a finished run. -/
theorem mo287690_returns_transfer {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g0 : ℝ → ℝ}
    {h : List (ℝ × ℝ)} {p : ℝ × ℝ} (hR : Returns step g0 h p) :
    ∃ T : ℝ, ∀ g' : ℝ → ℝ, (∀ y, y ≤ T → g' y = g0 y) → Returns step g' h p := by
  induction hR with
  | done hs => exact ⟨0, fun g' _ => Returns.done hs⟩
  | @query hh pp q hs _ ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨max T q, fun g' hg' => ?_⟩
    have hq : g' q = g0 q := hg' q (le_max_right _ _)
    apply Returns.query hs
    rw [hq]
    exact hT g' (fun y hy => hg' y (le_trans hy (le_max_left _ _)))

/-- A deterministic procedure returns a unique answer. -/
theorem mo287690_returns_unique {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ}
    {h : List (ℝ × ℝ)} {p : ℝ × ℝ} (hR : Returns step g h p) :
    ∀ p' : ℝ × ℝ, Returns step g h p' → p = p' := by
  induction hR with
  | done hs =>
    intro p' h2
    cases h2 with
    | done hs' =>
      rw [hs] at hs'
      exact Sum.inl.inj hs'
    | query hs' _ =>
      rw [hs] at hs'
      cases hs'
  | query hs _ ih =>
    intro p' h2
    cases h2 with
    | done hs' =>
      rw [hs] at hs'
      cases hs'
    | query hs' h3 =>
      rw [hs] at hs'
      cases hs'
      exact ih p' h3

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε hex
  obtain ⟨step, hstep⟩ := hex
  obtain ⟨p0, hR0, -⟩ := hstep (fun _ => 0)
  obtain ⟨T, hT⟩ := OMA.Helpers.mo287690_returns_transfer hR0
  set u : ℝ := (ε + 1) - p0.1 * (ε + 1) - p0.2 with hu
  set T' : ℝ := |T| + |u| + ε + 1 with hT'
  let g1 : ℝ → ℝ := fun y => if y ≤ T' then 0 else y - T'
  have hTT : T ≤ T' := by
    have h1 := le_abs_self T
    have h2 := abs_nonneg u
    linarith
  have hR1 : OMA.S_mo_287690.Returns step g1 [] p0 := by
    apply hT g1
    intro y hy
    have : y ≤ T' := le_trans hy hTT
    simp only [g1, if_pos this]
  obtain ⟨p1, hR1', hopt⟩ := hstep g1
  have hp : p1 = p0 := OMA.Helpers.mo287690_returns_unique hR1' p0 hR1
  subst hp
  have hgood : OMA.S_mo_287690.ErrorBound g1 1 T' 0 := by
    intro x hx
    have hnot : ¬ (1 * x + T' ≤ T') := by linarith
    simp only [g1, if_neg hnot]
    simp
  have key := hopt 1 T' 0 hgood (ε + 1) (by linarith)
  simp only [g1] at key
  split_ifs at key with hc
  · rw [sub_zero, zero_add, abs_of_pos (by linarith)] at key
    linarith
  · have h1 : (ε + 1) - (p1.1 * (ε + 1) + p1.2 - T') = u + T' := by
      rw [hu]; ring
    rw [h1, zero_add] at key
    have h2 := neg_abs_le u
    have h3 := abs_nonneg T
    have h4 : ε + 1 ≤ u + T' := by rw [hT']; linarith
    have h5 := le_abs_self (u + T')
    linarith
