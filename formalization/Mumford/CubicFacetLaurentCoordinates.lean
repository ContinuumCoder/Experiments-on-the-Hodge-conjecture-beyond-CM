import Mumford.CubicExceptionalOrbitEquation
import Mumford.CubicFacetScheme

/-! Separating the high-weight coordinate in the Laurent algebra of an
actual exceptional facet. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

set_option maxHeartbeats 2100000

abbrev Torus (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

private def splitFirst (n : ℕ) : (Fin (n + 1) → ℤ) ≃+ (ℤ × (Fin n → ℤ)) where
  toFun u := (u 0, fun j => u j.succ)
  invFun u := Fin.cons u.1 u.2
  left_inv u := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  right_inv _ := rfl
  map_add' _ _ := rfl

private def finiteTorusSuccIso (n : ℕ) : Torus (n + 1) ≃+* LaurentPolynomial (Torus n) :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ (splitFirst n)).trans AddMonoidAlgebra.curryRingEquiv

theorem finiteTorus_isDomain (n : ℕ) : IsDomain (Torus n) := by
  induction n with
  | zero =>
    let e := AddMonoidAlgebra.uniqueRingEquiv (R := ℂ) (Fin 0 → ℤ)
    exact e.injective.isDomain e.toRingHom
  | succ n ih =>
    let : IsDomain (Torus n) := ih
    let : IsDomain (LaurentPolynomial (Torus n)) :=
      IsLocalization.Away.isDomain (R := (Torus n)[X]) (S := LaurentPolynomial (Torus n))
        Polynomial.X_ne_zero
    let e := finiteTorusSuccIso n
    exact e.injective.isDomain e.toRingHom

private abbrev v (a : NewtonAxis) := exceptionalFacetRay a
private abbrev SliceIndex (a : NewtonAxis) := {j : Fin 5 // j ≠ raySliceOmitted (v a)}

private def slots (a : NewtonAxis) : Option (Fin 3) → Fin 5
  | none => variableIndex a.coordinate
  | some j => ![0, variableIndex (exceptionalLowerAxes a).1.coordinate,
       variableIndex (exceptionalLowerAxes a).2.coordinate] j

private theorem slots_mem (a : NewtonAxis) (j : Option (Fin 3)) :
    slots a j ≠ raySliceOmitted (v a) := by
  cases a <;> revert j <;> decide

private def slotEquiv (a : NewtonAxis) : Option (Fin 3) ≃ SliceIndex a :=
  Equiv.ofBijective (fun j => ⟨slots a j, slots_mem a j⟩) (by
    cases a <;> decide)

/-- A choice of Laurent variable separates one character from the three
parameter characters. -/
def splitOrbitCharacters {I : Type*} (coordinate : Option (Fin 3) ≃ I) :
    (I → ℤ) ≃+ ℤ × (Fin 3 → ℤ) where
  toFun u := (u (coordinate none), fun j => u (coordinate (some j)))
  invFun u j := (coordinate.symm j).elim u.1 u.2
  left_inv u := by
    funext j
    obtain ⟨k,rfl⟩ := coordinate.surjective j
    simp only [Equiv.symm_apply_apply]
    cases k <;> rfl
  right_inv u := by
    ext j <;> simp
  map_add' _ _ := rfl

/-- In each native facet, z and the two low-weight axes are the
three coefficient variables. The high-weight axis is the fourth. -/
def facetSliceCharacters (a : NewtonAxis) : (SliceIndex a → ℤ) ≃+ ℤ × (Fin 3 → ℤ) :=
  splitOrbitCharacters (slotEquiv a)

def facetSliceLaurent (a : NewtonAxis) : AddMonoidAlgebra ℂ (SliceIndex a → ℤ) ≃+*
    LaurentPolynomial (Torus 3) :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ (facetSliceCharacters a)).trans AddMonoidAlgebra.curryRingEquiv

private theorem facet_positive (a : NewtonAxis) : 5 ≤ (v a).val := by
  cases a <;> decide

private def facetPowers (a : NewtonAxis) : (NewtonVariable →₀ ℕ) →+ (SliceIndex a → ℤ) :=
  ((raySliceCharacters (v a) (facet_positive a)).toAddMonoidHom.comp
    (normalizeRayCharacter (v a) (facet_positive a))).comp polynomialCharacter

def facetFaceLaurentMap (a : NewtonAxis) :
    MvPolynomial NewtonVariable ℂ →+* LaurentPolynomial (Torus 3) :=
  (facetSliceLaurent a).toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom ℂ (facetPowers a))

private theorem facetFaceLaurentMap_X (a : NewtonAxis) (i : NewtonVariable) :
    facetFaceLaurentMap a (X i) =
      let n := facetSliceCharacters a (facetPowers a (Finsupp.single i 1))
      AddMonoidAlgebra.single n.1 (AddMonoidAlgebra.single n.2 1) := by
  change facetSliceLaurent a (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp only [facetSliceLaurent, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single]
  generalize facetSliceCharacters a (facetPowers a (Finsupp.single i 1)) = n
  rcases n with ⟨k,w⟩
  exact AddMonoidAlgebra.curryRingEquiv_single k w 1

theorem coordinatePower_eq (i : NewtonVariable) (j : Fin 5) :
    polynomialCharacter (Finsupp.single i 1) j = if j = variableIndex i then 1 else 0 := by
  change (↑(Finsupp.single i (1 : ℕ) (variableIndex.symm j)) : ℤ) = _
  by_cases h : j = variableIndex i
  · subst j
    simp
  · have hn : i ≠ variableIndex.symm j := fun e => h (by rw [e, Equiv.apply_symm_apply])
    simp [h, hn]

private theorem facetPower_coordinate (a : NewtonAxis) (k : Option (Fin 3)) (i : NewtonVariable) :
    facetPowers a (Finsupp.single i 1) (slotEquiv a k) =
      if slots a k = variableIndex i then 1 else 0 := by
  change raySliceCharacters (v a) (facet_positive a)
    (normalizeRayCharacter (v a) (facet_positive a) (polynomialCharacter (Finsupp.single i 1)))
    (slotEquiv a k) = _
  rw [raySliceCharacters_normalize]
  change polynomialCharacter (Finsupp.single i 1) (slots a k) -
    polynomialCharacter (Finsupp.single i 1) (raySliceOmitted (v a)) *
      normalizationCharacter (v a) (slots a k) = _
  have h : normalizationCharacter (v a) (slots a k) = 0 := by
    cases a <;> revert k <;> decide
  simp [h, coordinatePower_eq]

abbrev facetParameterCoordinate (j : Fin 3) : Torus 3 :=
  AddMonoidAlgebra.single (Pi.single j 1) 1

/-- The one omitted coordinate specializes to one on the actual facet
slice. The high-weight coordinate is identified with the Laurent
variable itself. -/
theorem facetFaceLaurentMap_pivots (a : NewtonAxis) :
    facetFaceLaurentMap a (X NewtonVariable.t) = 1 ∧
      facetFaceLaurentMap a (X a.coordinate) = (LaurentPolynomial.T 1 : LaurentPolynomial (Torus 3)) := by
  have ht (k : Option (Fin 3)) : slots a k ≠ variableIndex NewtonVariable.t := by
    cases a <;> revert k <;> decide
  have hh (j : Fin 3) : slots a (some j) ≠ variableIndex a.coordinate := by
    cases a <;> revert j <;> decide
  constructor
  · rw [facetFaceLaurentMap_X]
    change AddMonoidAlgebra.single (facetPowers a _ (slotEquiv a none))
      (AddMonoidAlgebra.single (fun j => facetPowers a _ (slotEquiv a (some j))) 1) = 1
    rw [facetPower_coordinate, ite_eq_right (ht none)]
    have e : (fun j => facetPowers a (Finsupp.single NewtonVariable.t 1) (slotEquiv a (some j))) = 0 := by
      funext j
      simp [facetPower_coordinate, ht]
    rw [e]
    rfl
  · rw [facetFaceLaurentMap_X]
    change AddMonoidAlgebra.single (facetPowers a _ (slotEquiv a none))
      (AddMonoidAlgebra.single (fun j => facetPowers a _ (slotEquiv a (some j))) 1) = _
    rw [facetPower_coordinate, ite_eq_left (show slots a none = variableIndex a.coordinate from rfl)]
    have e : (fun j => facetPowers a (Finsupp.single a.coordinate 1) (slotEquiv a (some j))) = 0 := by
      funext j
      simp [facetPower_coordinate, hh]
    rw [e]
    rfl

#print axioms facetFaceLaurentMap_pivots

theorem facetFaceLaurentMap_C (a : NewtonAxis) (c : ℂ) :
    facetFaceLaurentMap a (C c) = LaurentPolynomial.C (algebraMap ℂ (Torus 3) c) := by
  change facetSliceLaurent a (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c)) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  simp only [facetSliceLaurent, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single, map_zero]
  change AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single (0, 0) c) = _
  rw [AddMonoidAlgebra.curryRingEquiv_single]
  rfl

private def lowCoordinates (a : NewtonAxis) : Fin 3 → NewtonVariable :=
  ![.z, (exceptionalLowerAxes a).1.coordinate, (exceptionalLowerAxes a).2.coordinate]

theorem facetFaceLaurentMap_lowCoordinates (a : NewtonAxis) (j : Fin 3) :
    facetFaceLaurentMap a (X (lowCoordinates a j)) = LaurentPolynomial.C (facetParameterCoordinate j) := by
  have hhigh : slots a none ≠ variableIndex (lowCoordinates a j) := by
    cases a <;> revert j <;> decide
  have hlow (k : Fin 3) : slots a (some k) = variableIndex (lowCoordinates a j) ↔ j = k := by
    cases a <;> revert j k <;> decide
  rw [facetFaceLaurentMap_X]
  change AddMonoidAlgebra.single (facetPowers a _ (slotEquiv a none))
    (AddMonoidAlgebra.single (fun k => facetPowers a _ (slotEquiv a (some k))) 1) = _
  rw [facetPower_coordinate, ite_eq_right hhigh]
  have e : (fun k => facetPowers a (Finsupp.single (lowCoordinates a j) 1) (slotEquiv a (some k))) =
      Pi.single j 1 := by
    funext k
    simp [facetPower_coordinate, hlow, Pi.single_apply, eq_comm]
  rw [e]
  rfl

theorem facetFaceLaurentMap_axisQuartic (a : NewtonAxis) (j : Fin 2) (f : ℂ[X]) :
    let b := ![(exceptionalLowerAxes a).1, (exceptionalLowerAxes a).2] j
    let u := facetParameterCoordinate j.succ
    facetFaceLaurentMap a (axisQuartic b f) = LaurentPolynomial.C
      (algebraMap ℂ (Torus 3) (f.coeff 1) * u + algebraMap ℂ (Torus 3) (f.coeff 2) * u ^ 2 +
        algebraMap ℂ (Torus 3) (f.coeff 3) * u ^ 3 + algebraMap ℂ (Torus 3) (f.coeff 4) * u ^ 4) := by
  intro b u
  have hu : facetFaceLaurentMap a (X b.coordinate) = LaurentPolynomial.C u := by
    have e : lowCoordinates a j.succ = b.coordinate := by
      fin_cases j <;> rfl
    exact e ▸ facetFaceLaurentMap_lowCoordinates a j.succ
  rw [axisQuartic]
  simp only [map_add, map_mul, map_pow, facetFaceLaurentMap_C, hu, (facetFaceLaurentMap_pivots a).1,
    one_pow, mul_one]

#print axioms facetFaceLaurentMap_lowCoordinates
#print axioms facetFaceLaurentMap_axisQuartic

private def weightTransport {r s : Fin 11} (h : r = s) : zeroWeight r ≃+ zeroWeight s := by
  subst s
  exact AddEquiv.refl _

private theorem weightTransport_normalize {r s : Fin 11} (h : r = s) (hr : 5 ≤ r.val)
    (hs : 5 ≤ s.val) (u : LatticeCharacter) :
    weightTransport h (normalizeRayCharacter r hr u) = normalizeRayCharacter s hs u := by
  subst s
  rfl

/-- The literal exceptional orbit in an arbitrary Newton chart uses
the facet slice coordinates after a unimodular change of character lattice. -/
def chartFacetRingEquiv (a : Fin 29) (i : Fin 5) (b : NewtonAxis)
    (h : (chart a).point i = v b) : AddMonoidAlgebra ℂ ({j : Fin 5 // j ≠ i} → ℤ) ≃+*
      LaurentPolynomial (Torus 3) :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ (((rayOrbitChartCharacters a i).symm.trans
    (weightTransport h)).trans (raySliceCharacters (v b) (facet_positive b)))).trans
      (facetSliceLaurent b)

theorem chartFacetRingEquiv_face (a : Fin 29) (i : Fin 5) (b : NewtonAxis)
    (h : (chart a).point i = v b) (hi : 5 ≤ ((chart a).point i).val)
    (F : MvPolynomial NewtonVariable ℂ) :
    chartFacetRingEquiv a i b h (faceOrbitHom a i hi F) = facetFaceLaurentMap b F := by
  apply congrArg (facetSliceLaurent b)
  change (((AddMonoidAlgebra.mapDomainRingEquiv ℂ _).toRingHom).comp (faceOrbitHom a i hi)) F =
    (AddMonoidAlgebra.mapDomainRingHom ℂ (facetPowers b)) F
  rw [AddMonoidAlgebra.toRingHom_mapDomainRingEquiv, faceOrbitHom, ← AddMonoidAlgebra.mapDomainRingHom_comp]
  apply congrArg (fun k : (NewtonVariable →₀ ℕ) →+ (SliceIndex b → ℤ) =>
    AddMonoidAlgebra.mapDomainRingHom ℂ k F)
  apply AddMonoidHom.ext
  intro d
  funext j
  change raySliceCharacters (v b) (facet_positive b) (weightTransport h
      ((rayOrbitChartCharacters a i).symm (rayOrbitChartCharacters a i
        (normalizeRayCharacter ((chart a).point i) hi (polynomialCharacter d))))) j = _
  rw [AddEquiv.symm_apply_apply, weightTransport_normalize h hi (facet_positive b)]
  rfl

#print axioms chartFacetRingEquiv_face

end
end Mumford.Cubic.Toric
