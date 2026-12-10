import OMAStatements.S_mo_355868
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_355868

def mo355868_tri : Polygon := ⟨3, le_refl 3⟩
def mo355868_sq : Polygon := ⟨4, by norm_num⟩

theorem mo355868_tri_two : twoSegments mo355868_tri := by
  unfold twoSegments incident mo355868_tri
  decide

theorem mo355868_sq_two : twoSegments mo355868_sq := by
  unfold twoSegments incident mo355868_sq
  decide

theorem mo355868_not_equiv : ¬ combinatoriallyEquivalent mo355868_tri mo355868_sq := by
  rintro ⟨ve, -, -⟩
  have h : mo355868_tri.n = mo355868_sq.n := Fin.equiv_iff_eq.mp ⟨ve⟩
  exact absurd h (by decide)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_355868.main :=
  ⟨OMA.Helpers.mo355868_tri, OMA.Helpers.mo355868_sq, OMA.Helpers.mo355868_tri_two,
    OMA.Helpers.mo355868_sq_two, OMA.Helpers.mo355868_not_equiv⟩
