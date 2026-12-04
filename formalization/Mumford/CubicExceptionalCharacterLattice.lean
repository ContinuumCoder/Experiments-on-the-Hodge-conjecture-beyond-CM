import Mumford.CubicToricCharacterOverlap

/-! Laurent coordinates on the open orbit of each actual exceptional ray. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

noncomputable section

def rayPairing (v : Fin 11) : LatticeCharacter →+ ℤ where
  toFun u := characterPairing u v
  map_zero' := by simp [characterPairing]
  map_add' u w := by simp [characterPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

abbrev zeroWeight (v : Fin 11) := (rayPairing v).ker

def normalizationCharacter (v : Fin 11) : LatticeCharacter :=
  if v = 9 then Pi.single 0 1 - Pi.single 4 1 else Pi.single 4 1

private theorem normalizationCharacter_weight (v : Fin 11) (hv : 5 ≤ v.val) :
    rayPairing v (normalizationCharacter v) = 1 := by
  have h : 5 ≤ v.val → characterPairing (normalizationCharacter v) v = 1 := by
    revert v
    decide
  exact h hv

/-- Restrict a Laurent character to the slice where the normalizing
coordinate equals one. For the binomial ray this coordinate is z/t,
and for the other five it is t. -/
def normalizeRayCharacter (v : Fin 11) (hv : 5 ≤ v.val) : LatticeCharacter →+ zeroWeight v where
  toFun u := ⟨u - (rayPairing v u) • normalizationCharacter v, by
    change rayPairing v (u - (rayPairing v u) • normalizationCharacter v) = 0
    rw [map_sub, map_zsmul, normalizationCharacter_weight v hv]
    simp⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : LatticeCharacter) - (rayPairing v 0) • normalizationCharacter v = 0
    rw [map_zero, zero_smul, sub_zero]
  map_add' u w := by
    apply Subtype.ext
    change u + w - (rayPairing v (u + w)) • normalizationCharacter v =
      (u - (rayPairing v u) • normalizationCharacter v) +
        (w - (rayPairing v w) • normalizationCharacter v)
    rw [map_add, add_zsmul]
    abel

theorem normalizeRayCharacter_of_weight_zero (v : Fin 11) (hv : 5 ≤ v.val) (u : zeroWeight v) :
    normalizeRayCharacter v hv u.val = u := by
  apply Subtype.ext
  change u.val - (rayPairing v u.val) • normalizationCharacter v = u.val
  have h : rayPairing v u.val = 0 := u.property
  rw [h, zero_smul, sub_zero]

theorem normalizeRayCharacter_on_slice (v : Fin 11) (hv : 5 ≤ v.val) :
    normalizeRayCharacter v hv (normalizationCharacter v) = 0 := by
  apply Subtype.ext
  change normalizationCharacter v - (rayPairing v (normalizationCharacter v)) •
    normalizationCharacter v = 0
  rw [normalizationCharacter_weight v hv, one_zsmul, sub_self]

/-- On the binomial chart the relation is z/t=1 and we omit z from
the Laurent generators. On the facet charts the relation is t=1. -/
def raySliceOmitted (v : Fin 11) : Fin 5 := if v = 9 then 0 else 4

private theorem normalizingCharacter_omitted (v : Fin 11) :
    normalizationCharacter v (raySliceOmitted v) = 1 := by
  revert v
  decide

private def completeSliceCharacter (v : Fin 11)
    (z : {j : Fin 5 // j ≠ raySliceOmitted v} → ℤ) (k : Fin 5) : ℤ :=
  if h : k ≠ raySliceOmitted v then z ⟨k,h⟩ else 0

private theorem complete_normalizing_difference (v : Fin 11) (u : LatticeCharacter) :
    completeSliceCharacter v
        (fun j => u j.val - u (raySliceOmitted v) * normalizationCharacter v j.val) =
      u - u (raySliceOmitted v) • normalizationCharacter v := by
  funext j
  by_cases h : j = raySliceOmitted v
  · rw [h]
    simp [completeSliceCharacter, normalizingCharacter_omitted]
  · simp [completeSliceCharacter, h]

/-- The original-coordinate slice gives explicit Laurent generators
of the same degree-zero character lattice. -/
def raySliceCharacters (v : Fin 11) (hv : 5 ≤ v.val) :
    zeroWeight v ≃+ ({j : Fin 5 // j ≠ raySliceOmitted v} → ℤ) where
  toFun u j := u.val j.val - u.val (raySliceOmitted v) * normalizationCharacter v j.val
  invFun z := normalizeRayCharacter v hv (completeSliceCharacter v z)
  left_inv u := by
    change normalizeRayCharacter v hv (completeSliceCharacter v _) = u
    rw [complete_normalizing_difference, map_sub, map_zsmul, normalizeRayCharacter_on_slice,
      smul_zero, sub_zero, normalizeRayCharacter_of_weight_zero]
  right_inv z := by
    funext j
    change (normalizeRayCharacter v hv (completeSliceCharacter v z)).val j.val -
      (normalizeRayCharacter v hv (completeSliceCharacter v z)).val (raySliceOmitted v) *
        normalizationCharacter v j.val = z j
    change (completeSliceCharacter v z j.val -
      rayPairing v (completeSliceCharacter v z) * normalizationCharacter v j.val) -
      (completeSliceCharacter v z (raySliceOmitted v) -
        rayPairing v (completeSliceCharacter v z) * normalizationCharacter v (raySliceOmitted v)) *
        normalizationCharacter v j.val = z j
    simp [completeSliceCharacter, j.property, normalizingCharacter_omitted]
  map_add' u w := by
    funext j
    change u.val j + w.val j - (u.val (raySliceOmitted v) + w.val (raySliceOmitted v)) *
      normalizationCharacter v j = _
    change _ = u.val j - u.val (raySliceOmitted v) * normalizationCharacter v j +
      (w.val j - w.val (raySliceOmitted v) * normalizationCharacter v j)
    ring

/-- Converting a character to the original-coordinate slice first
uses precisely the indicated normalizing relation. -/
theorem raySliceCharacters_normalize (v : Fin 11) (hv : 5 ≤ v.val) (u : LatticeCharacter)
    (j : {j : Fin 5 // j ≠ raySliceOmitted v}) :
    raySliceCharacters v hv (normalizeRayCharacter v hv u) j =
      u j.val - u (raySliceOmitted v) * normalizationCharacter v j.val := by
  change (u j.val - rayPairing v u * normalizationCharacter v j.val) -
    (u (raySliceOmitted v) - rayPairing v u * normalizationCharacter v (raySliceOmitted v)) *
      normalizationCharacter v j.val = _
  rw [normalizingCharacter_omitted]
  ring

/-- Quotienting the character lattice by the scaling character gives
the same rank-four lattice as setting the chosen chart exponent to zero.
The inverse is obtained from the actual integral inverse of that chart. -/
def rayOrbitChartCharacters (a : Fin 29) (i : Fin 5) :
    zeroWeight ((chart a).point i) ≃+ ({j : Fin 5 // j ≠ i} → ℤ) where
  toFun u j := chartCharacterPowers a u.val j
  invFun z :=
    let x (j : Fin 5) := if h : j ≠ i then z ⟨j,h⟩ else 0
    ⟨chartCharacterOfPowers a x, by
      change characterPairing (chartCharacterOfPowers a x) ((chart a).point i) = 0
      rw [← chartCharacterPowers_eq_pairing, chartCharacterPowers_characterOfPowers]
      simp [x]⟩
  left_inv u := by
    apply Subtype.ext
    let x (j : Fin 5) := if j ≠ i then chartCharacterPowers a u.val j else 0
    change chartCharacterOfPowers a x = u.val
    have hx : x = chartCharacterPowers a u.val := by
      funext j
      by_cases h : j = i
      · subst j
        have hu : characterPairing u.val ((chart a).point i) = 0 := u.property
        simp [x, chartCharacterPowers_eq_pairing, hu]
      · simp [x, h]
    rw [hx, chartCharacterOfPowers_characterPowers]
  right_inv z := by
    funext j
    let x (j : Fin 5) := if h : j ≠ i then z ⟨j,h⟩ else 0
    change chartCharacterPowers a (chartCharacterOfPowers a x) j = z j
    rw [chartCharacterPowers_characterOfPowers]
    simp [x, j.property]
  map_add' u w := by
    funext j
    change chartCharacterPowers a (u.val + w.val) j = _
    rw [chartCharacterPowers, Matrix.mulVec_add]
    rfl

/-- The Laurent coordinate rings of the ray slice and of the chart's
open divisor orbit are identified by the integral chart matrix. -/
def rayOrbitChartLaurent (a : Fin 29) (i : Fin 5) :
    AddMonoidAlgebra ℂ (zeroWeight ((chart a).point i)) ≃+*
      AddMonoidAlgebra ℂ ({j : Fin 5 // j ≠ i} → ℤ) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (rayOrbitChartCharacters a i)

#print axioms rayOrbitChartLaurent
#print axioms normalizeRayCharacter_on_slice
#print axioms raySliceCharacters_normalize

end
end Mumford.Cubic.Toric
