import OMAStatements.S_mo_335567
import Mathlib

/-! Proof for mo-335567. Write x = n m k by the first Iwasawa decomposition and
n = a u by the nested decomposition, with u in both N1 and M. Then
x = a (u m) k is the second decomposition, and the character of u m equals the
character of m since characters are trivial on u. -/

theorem OMA.solution : type_of% @OMA.S_mo_335567.main := by
  intro G _ N₁ M₁ N M K hM nested iwasawa X₁ X _ _ restrict χ₁ χ restriction unipotent H₁ H
    height₁ height x
  ext c
  obtain ⟨n, hn, m, hm, k, hk, rfl⟩ := iwasawa x
  obtain ⟨a, ha, u, hu1, huM, rfl⟩ := nested n hn
  have e : a * u * m * k = a * (u * m) * k := by simp only [mul_assoc]
  rw [AddMonoidHom.comp_apply, height₁ _ hn m hm k hk, restriction, e,
    height a ha (u * m) (M.mul_mem huM (hM hm)) k hk c]
  congr 1
  have hsub : (⟨u * m, M.mul_mem huM (hM hm)⟩ : M) = ⟨u, huM⟩ * ⟨m, hM hm⟩ := rfl
  rw [hsub, map_mul, unipotent c u huM hu1, one_mul]
