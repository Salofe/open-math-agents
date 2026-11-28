import OMAStatements.S_arxiv_2108_08753
import Mathlib

namespace OMA.Helpers

open OMA.S_arxiv_2108_08753

/-- A box of vertices `(x, y)` with `x < m` and `q ≤ y < 2 q`, as residues mod `p`. -/
def parabolaBox (p m q : ℕ) : Finset (ZMod p × ZMod p) :=
  ((Finset.range m) ×ˢ (Finset.Ico q (2 * q))).image
    (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))

/-- When `4 m^2 ≤ q` and `4 q ≤ p`, the box is independent in the parabola graph: the square of
`x + z` stays below `q`, while `y + w` lies in `[2 q, p)`. -/
theorem parabolaBox_indep (p m q : ℕ) (hq : 4 * m ^ 2 ≤ q) (hp : 4 * q ≤ p) :
    IsParabolaIndep p (parabolaBox p m q) := by
  intro u hu v hv hadj
  simp only [parabolaBox, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_Ico] at hu hv
  obtain ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, rfl⟩ := hu
  obtain ⟨⟨z, w⟩, ⟨hz, hw1, hw2⟩, rfl⟩ := hv
  obtain ⟨-, h⟩ := hadj
  have h' : (((x + z) ^ 2 : ℕ) : ZMod p) = ((y + w : ℕ) : ZMod p) := by
    push_cast
    exact h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have hxz : x + z < 2 * m := by omega
  have hsq : (x + z) ^ 2 < (2 * m) ^ 2 := Nat.pow_lt_pow_left hxz (by norm_num)
  have h1 : (x + z) ^ 2 < y + w := by nlinarith
  have h2 : y + w < p := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h'
  omega

theorem parabolaBox_card (p m q : ℕ) (hm : m ≤ p) (hp : 2 * q ≤ p) :
    (parabolaBox p m q).card = m * q := by
  rw [parabolaBox, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
    congr 1
    omega
  · intro a ha b hb hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico,
      Set.mem_Ico] at ha hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1 h2
    exact Prod.ext h1 h2

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_08753.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (1 / 8) (by norm_num)
  obtain ⟨r, hr⟩ := exists_nat_gt (max (32 * C) 1)
  have hr1 : (1 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hrC : 32 * C < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr1' : 1 ≤ r := by exact_mod_cast hr1.le
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (16 * (2 * r ^ 2) ^ 2) (by positivity)
  have hq : 4 * (2 * r ^ 2) ^ 2 ≤ p / 4 := by omega
  have hqp : 4 * (p / 4) ≤ p := by omega
  have hindep := OMA.Helpers.parabolaBox_indep p (2 * r ^ 2) (p / 4) hq hqp
  have hmp : 2 * r ^ 2 ≤ p := by nlinarith
  have hcard := OMA.Helpers.parabolaBox_card p (2 * r ^ 2) (p / 4) hmp (by omega)
  have h2p : 2 < p := by nlinarith
  have hb := hC p hp h2p _ hindep
  rw [hcard] at hb
  have hpp : p * p ≤ (4 * r) ^ 8 := by nlinarith
  have hppR : ((p : ℝ) * p) ≤ ((4 * r : ℕ) : ℝ) ^ 8 := by exact_mod_cast hpp
  have key : ((p : ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ (4 * (r : ℝ)) ^ 5 := by
    calc ((p : ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8)
        ≤ (((4 * r : ℕ) : ℝ) ^ 8) ^ ((1 / 2 : ℝ) + 1 / 8) :=
          Real.rpow_le_rpow (by positivity) hppR (by norm_num)
      _ = (4 * (r : ℝ)) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hlow : (32 : ℝ) * (r : ℝ) ^ 6 ≤ ((2 * r ^ 2 * (p / 4) : ℕ) : ℝ) := by
    have : 32 * r ^ 6 ≤ 2 * r ^ 2 * (p / 4) := by
      have : 2 * r ^ 2 * (4 * (2 * r ^ 2) ^ 2) ≤ 2 * r ^ 2 * (p / 4) :=
        Nat.mul_le_mul_left _ hq
      nlinarith
    exact_mod_cast this
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * ((p : ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
    have : (0 : ℝ) < (r : ℝ) ^ 6 := by positivity
    linarith
  · have h5 : C * ((p : ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ C * (4 * (r : ℝ)) ^ 5 :=
      mul_le_mul_of_nonneg_left key hC0.le
    have hr0 : (0 : ℝ) < (r : ℝ) ^ 5 := by positivity
    have : C * (4 * (r : ℝ)) ^ 5 < 32 * (r : ℝ) ^ 6 := by
      have e : C * (4 * (r : ℝ)) ^ 5 = (32 * C) * (32 * (r : ℝ) ^ 5) := by ring
      have e2 : 32 * (r : ℝ) ^ 6 = (r : ℝ) * (32 * (r : ℝ) ^ 5) := by ring
      rw [e, e2]
      exact mul_lt_mul_of_pos_right hrC (by positivity)
    linarith
