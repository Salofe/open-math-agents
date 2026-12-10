import OMAStatements.S_mo_169297
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_169297 Finset

variable {n d k : ℕ}

theorem mo169297_moves_pos (d k : ℕ) : (0:ℝ) < (moves d k : ℝ) := by
  unfold moves
  exact_mod_cast Fintype.card_pos

theorem mo169297_sum_one (d k : ℕ) : ∑ _m : Move d k, (1:ℝ) = (moves d k : ℝ) := by
  simp [moves]

theorem mo169297_surv_adj (t : ℕ) (x : Config n d k) (hx : adjacent x) :
    survival t x = 0 := by
  cases t <;> simp [survival, hx]

theorem mo169297_surv_succ (t : ℕ) (x : Config n d k) (hx : ¬ adjacent x) :
    survival (t + 1) x = (∑ m : Move d k, survival t (advance x m)) / (moves d k : ℝ) := by
  simp [survival, hx]

theorem mo169297_surv_zero (x : Config n d k) (hx : ¬ adjacent x) : survival 0 x = 1 := by
  simp [survival, hx]

theorem mo169297_surv_bounds (t : ℕ) :
    ∀ x : Config n d k, 0 ≤ survival t x ∧ survival t x ≤ 1 := by
  induction t with
  | zero =>
    intro x
    by_cases hx : adjacent x
    · simp [mo169297_surv_adj 0 x hx]
    · simp [mo169297_surv_zero x hx]
  | succ t ih =>
    intro x
    by_cases hx : adjacent x
    · simp [mo169297_surv_adj _ x hx]
    · rw [mo169297_surv_succ t x hx]
      have hM := mo169297_moves_pos d k
      constructor
      · exact div_nonneg (sum_nonneg fun m _ => (ih _).1) hM.le
      · rw [div_le_one hM, ← mo169297_sum_one d k]
        exact sum_le_sum fun m _ => (ih _).2

theorem mo169297_tail_eq (t : ℕ) : ∀ x : Config n d k, tail t x = survival t x := by
  induction t with
  | zero =>
    intro x
    by_cases hx : adjacent x <;> simp [tail, pathSafe, survival, hx]
  | succ t ih =>
    intro x
    have hM := mo169297_moves_pos d k
    unfold tail
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Move d k)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, pathSafe, Fin.cons_zero, Fin.cons_succ]
    by_cases hx : adjacent x
    · simp [hx, survival]
    · simp only [hx, if_false]
      rw [mo169297_surv_succ t x hx]
      have h2 : ∀ m : Move d k, ∑ w : Fin t → Move d k, pathSafe t (advance x m) w =
          survival t (advance x m) * (moves d k : ℝ) ^ t := by
        intro m
        rw [← ih (advance x m)]
        unfold tail
        field_simp
      have h3 : ∀ m : Move d k, ∑ w : Fin t → Move d k, (pathSafe t (advance x m) fun i => w i) =
          survival t (advance x m) * (moves d k : ℝ) ^ t := h2
      rw [sum_congr rfl (fun m _ => h3 m), ← sum_mul, pow_succ]
      field_simp

theorem mo169297_mult (s m : ℕ) : ∀ x : Config n d k,
    survival (m + s) x ≤ survival m x * worst (@survival n d k s) := by
  have hM := mo169297_moves_pos d k
  induction m with
  | zero =>
    intro x
    by_cases hx : adjacent x
    · rw [mo169297_surv_adj _ x hx, mo169297_surv_adj _ x hx, zero_mul]
    · rw [zero_add, mo169297_surv_zero x hx, one_mul]
      exact le_sup' _ (mem_univ x)
  | succ m ih =>
    intro x
    by_cases hx : adjacent x
    · rw [mo169297_surv_adj _ x hx, mo169297_surv_adj _ x hx, zero_mul]
    · rw [show m + 1 + s = (m + s) + 1 by ring, mo169297_surv_succ _ x hx,
        mo169297_surv_succ _ x hx, div_mul_eq_mul_div, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun mv _ => ih _) hM.le

theorem mo169297_fin_ne (k : ℕ) : (0 : Fin (k + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

noncomputable def mo169297_pot (x : Config n d k) : ℕ :=
  ∑ h : Fin (d + 1), (x 0 h - x 1 h - (if h = 0 then 1 else 0) : ZMod (n + 2)).val

theorem mo169297_adj_of_pot (x : Config n d k) (h0 : mo169297_pot x = 0) : adjacent x := by
  refine ⟨0, 1, mo169297_fin_ne k, 0, true, ?_⟩
  funext h
  have hh := (Finset.sum_eq_zero_iff.mp h0) h (mem_univ h)
  rw [ZMod.val_eq_zero, sub_eq_zero] at hh
  unfold shift
  rw [Function.update_apply]
  by_cases hh0 : h = 0
  · subst hh0
    simp only [if_true] at hh ⊢
    rw [sub_eq_iff_eq_add'] at hh
    rw [hh]
  · simp only [hh0, if_false] at hh ⊢
    exact sub_eq_zero.mp hh

theorem mo169297_val_pred (n : ℕ) (a : ZMod (n + 2)) (ha : a.val ≠ 0) :
    (a - 1).val + 1 = a.val := by
  have h1 : (1 : ZMod (n + 2)).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_sub (by rw [h1]; omega), h1]
  omega

theorem mo169297_pot_step (x : Config n d k) (hp : mo169297_pot x ≠ 0) :
    ∃ mv : Move d k, mo169297_pot (advance x mv) + 1 = mo169297_pot x := by
  obtain ⟨h, -, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  refine ⟨(0, h, false), ?_⟩
  have e0 : advance x (0, h, false) 0 = Function.update (x 0) h (x 0 h + -1) := by
    simp [advance, shift]
  have e1 : advance x (0, h, false) 1 = x 1 := by
    simp only [advance]
    exact Function.update_of_ne (mo169297_fin_ne k).symm _ _
  unfold mo169297_pot
  rw [e0, e1, ← Finset.add_sum_erase _ _ (mem_univ h), ← Finset.add_sum_erase _ _ (mem_univ h)]
  have hrest : ∑ h' ∈ univ.erase h,
      ((Function.update (x 0) h (x 0 h + -1)) h' - x 1 h' -
        (if h' = 0 then 1 else 0) : ZMod (n + 2)).val =
      ∑ h' ∈ univ.erase h, (x 0 h' - x 1 h' - (if h' = 0 then 1 else 0) : ZMod (n + 2)).val := by
    refine sum_congr rfl (fun h' hh' => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hh')]
  rw [hrest, Function.update_self]
  have := mo169297_val_pred n (x 0 h - x 1 h - (if h = 0 then 1 else 0)) hh
  rw [show x 0 h + -1 - x 1 h - (if h = 0 then (1 : ZMod (n + 2)) else 0) =
    (x 0 h - x 1 h - (if h = 0 then 1 else 0)) - 1 by ring]
  omega

theorem mo169297_pot_le (x : Config n d k) : mo169297_pot x ≤ (d + 1) * (n + 1) := by
  unfold mo169297_pot
  calc _ ≤ ∑ _h : Fin (d + 1), (n + 1) := sum_le_sum fun h _ => by
          have := ZMod.val_lt (x 0 h - x 1 h - (if h = 0 then 1 else 0))
          omega
    _ = (d + 1) * (n + 1) := by simp

theorem mo169297_hit (p : ℕ) : ∀ x : Config n d k, mo169297_pot x ≤ p →
    survival p x ≤ 1 - (1 / (moves d k : ℝ)) ^ p := by
  have hM := mo169297_moves_pos d k
  have hM1 : (1:ℝ) ≤ moves d k := by
    have : 0 < moves d k := by exact_mod_cast hM
    exact_mod_cast this
  have hq0 : 0 ≤ 1 / (moves d k : ℝ) := by positivity
  have hq1 : 1 / (moves d k : ℝ) ≤ 1 := by rw [div_le_one hM]; exact hM1
  induction p with
  | zero =>
    intro x hx
    have h0 : mo169297_pot x = 0 := by omega
    rw [mo169297_surv_adj 0 x (mo169297_adj_of_pot x h0)]
    simp
  | succ p ih =>
    intro x hx
    by_cases hadj : adjacent x
    · rw [mo169297_surv_adj _ x hadj]
      have := pow_le_one₀ hq0 hq1 (n := p + 1)
      linarith
    · have hp0 : mo169297_pot x ≠ 0 := fun h0 => hadj (mo169297_adj_of_pot x h0)
      obtain ⟨mv, hmv⟩ := mo169297_pot_step x hp0
      rw [mo169297_surv_succ p x hadj, ← Finset.add_sum_erase _ _ (mem_univ mv)]
      have hA := ih (advance x mv) (by omega)
      have hB : ∑ m ∈ univ.erase mv, survival p (advance x m) ≤ (moves d k : ℝ) - 1 := by
        calc _ ≤ ∑ m ∈ univ.erase mv, (1:ℝ) := sum_le_sum fun m _ => (mo169297_surv_bounds p _).2
          _ = (moves d k : ℝ) - 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ mv), card_univ, nsmul_eq_mul, mul_one,
              Nat.cast_sub Fintype.card_pos, Nat.cast_one]
            rfl
      rw [div_le_iff₀ hM]
      have e : (1 - (1 / (moves d k : ℝ)) ^ (p + 1)) * moves d k =
          moves d k - (1 / (moves d k : ℝ)) ^ p := by
        rw [sub_mul, one_mul, pow_succ, mul_assoc, one_div_mul_cancel hM.ne', mul_one]
      rw [e]
      linarith

theorem mo169297_worst_le_one (s : ℕ) : worst (@survival n d k s) ≤ 1 :=
  Finset.sup'_le _ _ (fun y _ => (mo169297_surv_bounds s y).2)

theorem mo169297_mono (a b : ℕ) (h : a ≤ b) (x : Config n d k) :
    survival b x ≤ survival a x := by
  have h1 := mo169297_mult (n := n) (d := d) (k := k) (b - a) a x
  rw [show a + (b - a) = b by omega] at h1
  have h2 := mo169297_worst_le_one (n := n) (d := d) (k := k) (b - a)
  have h3 := (mo169297_surv_bounds a x).1
  nlinarith

theorem mo169297_u_pos : 0 < unitError n d k := by
  unfold unitError
  have := mo169297_moves_pos d k
  positivity

theorem mo169297_u_le_one : unitError n d k ≤ 1 := by
  unfold unitError
  have hM := mo169297_moves_pos d k
  have hM1 : (1:ℝ) ≤ moves d k := by
    have : 0 < moves d k := by exact_mod_cast hM
    exact_mod_cast this
  exact pow_le_one₀ (by positivity) (by rw [div_le_one hM]; exact hM1)

theorem mo169297_SB (x : Config n d k) : survival (block n d) x ≤ 1 - unitError n d k := by
  have hM := mo169297_moves_pos d k
  have hM1 : (1:ℝ) ≤ moves d k := by
    have : 0 < moves d k := by exact_mod_cast hM
    exact_mod_cast this
  have hle : (d + 1) * (n + 1) ≤ block n d := by
    unfold block
    nlinarith
  have h1 := mo169297_hit ((d + 1) * (n + 1)) x (mo169297_pot_le x)
  have h2 := mo169297_mono _ _ hle x
  have h3 : unitError n d k ≤ (1 / (moves d k : ℝ)) ^ ((d + 1) * (n + 1)) := by
    unfold unitError
    exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hM]; exact hM1) hle
  linarith

theorem mo169297_decay (j r : ℕ) : ∀ x : Config n d k,
    survival (j * block n d + r) x ≤ (1 - unitError n d k) ^ j := by
  have hu1 := mo169297_u_le_one (n := n) (d := d) (k := k)
  induction j with
  | zero => intro x; simpa using (mo169297_surv_bounds r x).2
  | succ j ih =>
    intro x
    have h1 := mo169297_mult (n := n) (d := d) (k := k) (j * block n d + r) (block n d) x
    rw [show block n d + (j * block n d + r) = (j + 1) * block n d + r by ring] at h1
    have h2 : worst (@survival n d k (j * block n d + r)) ≤ (1 - unitError n d k) ^ j :=
      Finset.sup'_le _ _ (fun y _ => ih y)
    have h3 := mo169297_SB x
    have h4 : 0 ≤ worst (@survival n d k (j * block n d + r)) :=
      le_trans (mo169297_surv_bounds _ x).1 (le_sup' _ (mem_univ x))
    have h5 : 0 ≤ survival (block n d) x := (mo169297_surv_bounds _ x).1
    calc _ ≤ _ := h1
      _ ≤ (1 - unitError n d k) * (1 - unitError n d k) ^ j :=
          mul_le_mul h3 h2 h4 (by linarith)
      _ = _ := by ring

theorem mo169297_block_pos : 1 ≤ block n d := by
  unfold block
  nlinarith

theorem mo169297_blocks (j m : ℕ) (x : Config n d k) :
    ∑ t ∈ range ((j + m) * block n d), survival t x ≤
      ∑ t ∈ range (j * block n d), survival t x +
        (block n d : ℝ) * (1 - unitError n d k) ^ j *
          ∑ i ∈ range m, (1 - unitError n d k) ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (j + (m + 1)) * block n d = (j + m) * block n d + block n d by ring,
      sum_range_add, sum_range_succ]
    have h : ∑ r ∈ range (block n d), survival ((j + m) * block n d + r) x ≤
        (block n d : ℝ) * (1 - unitError n d k) ^ (j + m) := by
      calc _ ≤ ∑ r ∈ range (block n d), (1 - unitError n d k) ^ (j + m) :=
            sum_le_sum fun r _ => mo169297_decay (j + m) r x
        _ = _ := by simp
    rw [pow_add] at h
    nlinarith

theorem mo169297_partial (j N : ℕ) (x : Config n d k) :
    ∑ t ∈ range N, survival t x ≤
      ∑ t ∈ range (j * block n d), survival t x +
        (1 - unitError n d k) ^ j * ((block n d : ℝ) / unitError n d k) := by
  have hu := mo169297_u_pos (n := n) (d := d) (k := k)
  have hu1 := mo169297_u_le_one (n := n) (d := d) (k := k)
  have hB := mo169297_block_pos (n := n) (d := d)
  have hN : N ≤ (j + N) * block n d := by nlinarith
  have h1 : ∑ t ∈ range N, survival t x ≤ ∑ t ∈ range ((j + N) * block n d), survival t x :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN)
      (fun t _ _ => (mo169297_surv_bounds t x).1)
  have h2 := mo169297_blocks j N x
  have hg : ∑ i ∈ range N, (1 - unitError n d k) ^ i ≤ 1 / unitError n d k := by
    have e := geom_sum_mul_neg (1 - unitError n d k) N
    rw [show 1 - (1 - unitError n d k) = unitError n d k by ring] at e
    rw [le_div_iff₀ hu, e]
    have : 0 ≤ (1 - unitError n d k) ^ N := pow_nonneg (by linarith) N
    linarith
  have h3 : (block n d : ℝ) * (1 - unitError n d k) ^ j *
      ∑ i ∈ range N, (1 - unitError n d k) ^ i ≤
      (1 - unitError n d k) ^ j * ((block n d : ℝ) / unitError n d k) := by
    have hb : (0:ℝ) ≤ (block n d : ℝ) * (1 - unitError n d k) ^ j :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) j)
    calc _ ≤ (block n d : ℝ) * (1 - unitError n d k) ^ j * (1 / unitError n d k) :=
          mul_le_mul_of_nonneg_left hg hb
      _ = _ := by ring
  linarith

theorem mo169297_summable (x : Config n d k) : Summable (fun t => survival t x) :=
  summable_of_sum_range_le (fun t => (mo169297_surv_bounds t x).1)
    (fun N => mo169297_partial 0 N x)

theorem mo169297_mean_eq (x : Config n d k) : mean x = ∑' t, survival t x := by
  unfold mean
  simp_rw [mo169297_tail_eq]

theorem mo169297_tail_sum (N m : ℕ) : ∀ x : Config n d k,
    ∑ s ∈ range N, survival (m + s) x ≤ survival m x * worst (@mean n d k) := by
  have hM := mo169297_moves_pos d k
  induction m with
  | zero =>
    intro x
    by_cases hx : adjacent x
    · simp [mo169297_surv_adj _ x hx]
    · rw [mo169297_surv_zero x hx, one_mul]
      simp only [zero_add]
      calc _ ≤ ∑' t, survival t x := (mo169297_summable x).sum_le_tsum _
              (fun t _ => (mo169297_surv_bounds t x).1)
        _ = mean x := (mo169297_mean_eq x).symm
        _ ≤ _ := le_sup' _ (mem_univ x)
  | succ m ih =>
    intro x
    by_cases hx : adjacent x
    · simp [mo169297_surv_adj _ x hx]
    · have e : ∀ s, survival (m + 1 + s) x =
          (∑ mv : Move d k, survival (m + s) (advance x mv)) / (moves d k : ℝ) := by
        intro s
        rw [show m + 1 + s = (m + s) + 1 by ring, mo169297_surv_succ _ x hx]
      simp_rw [e]
      rw [← sum_div, sum_comm, mo169297_surv_succ _ x hx, div_mul_eq_mul_div, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun mv _ => ih _) hM.le

end OMA.Helpers

open OMA.Helpers OMA.S_mo_169297 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  refine ⟨fun t x => mo169297_tail_eq t x, fun j x => ⟨?_, ?_⟩, fun m hm => ?_⟩
  · rw [mo169297_mean_eq]
    exact (mo169297_summable x).sum_le_tsum _ (fun t _ => (mo169297_surv_bounds t x).1)
  · rw [mo169297_mean_eq]
    exact Real.tsum_le_of_sum_range_le (fun t => (mo169297_surv_bounds t x).1)
      (fun N => mo169297_partial j N x)
  · intro q a
    have hu := mo169297_u_pos (n := n) (d := d) (k := k)
    have hq : q < 1 := by
      show worst (@survival n d k m) < 1
      unfold worst
      rw [Finset.sup'_lt_iff]
      intro x _
      have h1 := mo169297_mono (block n d) m hm x
      have h2 := mo169297_SB x
      linarith
    have hW0 : ∀ x : Config n d k, 0 ≤ mean x := by
      intro x
      rw [mo169297_mean_eq]
      exact tsum_nonneg (fun t => (mo169297_surv_bounds t x).1)
    have hpm : ∀ x : Config n d k, partialMean m x ≤ mean x := by
      intro x
      rw [mo169297_mean_eq]
      exact (mo169297_summable x).sum_le_tsum _ (fun t _ => (mo169297_surv_bounds t x).1)
    have hWa : a ≤ worst (@mean n d k) := by
      show worst (@partialMean n d k m) ≤ worst (@mean n d k)
      unfold worst
      exact Finset.sup'_le _ _ (fun x _ => le_trans (hpm x) (le_sup' _ (mem_univ x)))
    refine ⟨hq, hWa, ?_⟩
    have hmean : ∀ x : Config n d k,
        mean x ≤ partialMean m x + q * worst (@mean n d k) := by
      intro x
      have hWn : 0 ≤ worst (@mean n d k) := le_trans (hW0 x) (le_sup' _ (mem_univ x))
      have hSq : survival m x ≤ q := le_sup' (fun y => survival m y) (mem_univ x)
      rw [mo169297_mean_eq]
      refine Real.tsum_le_of_sum_range_le (fun t => (mo169297_surv_bounds t x).1) (fun N => ?_)
      by_cases hN : N ≤ m
      · have h1 : ∑ t ∈ range N, survival t x ≤ partialMean m x :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN)
            (fun t _ _ => (mo169297_surv_bounds t x).1)
        have h2 : 0 ≤ q * worst (@mean n d k) :=
          mul_nonneg (le_trans (mo169297_surv_bounds m x).1 hSq) hWn
        linarith
      · obtain ⟨N', rfl⟩ : ∃ N', N = m + N' := ⟨N - m, by omega⟩
        rw [sum_range_add]
        have h1 := mo169297_tail_sum N' m x
        have h2 : survival m x * worst (@mean n d k) ≤ q * worst (@mean n d k) :=
          mul_le_mul_of_nonneg_right hSq hWn
        unfold partialMean
        linarith
    rw [le_div_iff₀ (by linarith)]
    obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Config n d k))
      (@mean n d k)
    have h1 := hmean x0
    have h2 : partialMean m x0 ≤ a := le_sup' (fun y => partialMean m y) (mem_univ x0)
    have h3 : worst (@mean n d k) = mean x0 := hx0
    rw [h3] at h1 ⊢
    nlinarith
