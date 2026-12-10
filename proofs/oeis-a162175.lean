import OMAStatements.S_oeis_a162175
import Mathlib

namespace OMA.Helpers

theorem a162175_weight_sq_le (g r w : ℕ) (hgw : g < w) (hwr : w ∣ r) (hw : w ≤ r / w) :
    (g + 1) * (g + 1) ≤ r := by
  have h1 : w * w ≤ w * (r / w) := Nat.mul_le_mul_left w hw
  have h2 : w * (r / w) = r := Nat.mul_div_cancel' hwr
  have h3 : (g + 1) * (g + 1) ≤ w * w := Nat.mul_le_mul hgw hgw
  calc (g + 1) * (g + 1) ≤ w * w := h3
    _ ≤ w * (r / w) := h1
    _ = r := h2

theorem a162175_real_bound (g r : ℕ) (h : (g + 1) * (g + 1) ≤ r) :
    (g : ℝ) ≤ Real.sqrt (r : ℝ) - 1 := by
  have hc : ((g : ℝ) + 1) * ((g : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast h
  have hs : (g : ℝ) + 1 ≤ Real.sqrt (r : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith [hc])
  linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n hn
  obtain ⟨_, w, hgw, hwr, _, hw⟩ := hn
  exact OMA.Helpers.a162175_real_bound _ _ (OMA.Helpers.a162175_weight_sq_le _ _ w hgw hwr hw)
