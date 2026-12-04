import Mumford.CubicFacetRationalOrbit

/-! The remaining exceptional ray has a binomial equation. On its
character slice z=t, solving for p leaves the torus in q, r and t. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

set_option maxHeartbeats 2100000

private abbrev r₉ : Fin 11 := 9
private theorem hr₉ : 5 ≤ r₉.val := by decide
private abbrev Slice := {j : Fin 5 // j ≠ raySliceOmitted r₉}

private def slot : Option (Fin 3) → Slice
  | none => ⟨1, by decide⟩
  | some j => ⟨![2,3,4] j, by fin_cases j <;> decide⟩

private def slotEquiv : Option (Fin 3) ≃ Slice := Equiv.ofBijective slot (by decide)

private def sliceEquiv : RaySliceRing r₉ ≃+* LaurentPolynomial ParameterTorus :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ (splitOrbitCharacters slotEquiv)).trans
    AddMonoidAlgebra.curryRingEquiv

private def faceMap : MvPolynomial NewtonVariable ℂ →+* LaurentPolynomial ParameterTorus :=
  sliceEquiv.toRingHom.comp (normalizedFaceLaurentHom r₉ hr₉)

private def expSlice (v : NewtonVariable) (k : Option (Fin 3)) : ℤ :=
  raySliceCharacters r₉ hr₉ (normalizeRayCharacter r₉ hr₉
    (polynomialCharacter (Finsupp.single v 1))) (slot k)

private theorem expSlice_eq (v : NewtonVariable) (k : Option (Fin 3)) :
    expSlice v k =
      (if (slot k).val = variableIndex v then 1 else 0) +
        (if v = NewtonVariable.z ∧ k = some 2 then 1 else 0) := by
  rw [expSlice, raySliceCharacters_normalize, coordinatePower_eq, coordinatePower_eq]
  revert v k
  decide

private theorem faceMap_X (v : NewtonVariable) :
    faceMap (X v) = AddMonoidAlgebra.single (expSlice v none)
      (AddMonoidAlgebra.single (fun j => expSlice v (some j)) 1) := by
  change sliceEquiv (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (Finsupp.single v 1) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp only [sliceEquiv, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single]
  change AddMonoidAlgebra.curryRingEquiv
    (AddMonoidAlgebra.single (expSlice v none, fun j => expSlice v (some j)) 1) = _
  exact AddMonoidAlgebra.curryRingEquiv_single _ _ _

private theorem binomialCoordinates :
    faceMap (X .p) = LaurentPolynomial.T 1 ∧
    faceMap (X .q) = LaurentPolynomial.C (facetParameterCoordinate 0) ∧
    faceMap (X .r) = LaurentPolynomial.C (facetParameterCoordinate 1) ∧
    faceMap (X .z) = LaurentPolynomial.C (facetParameterCoordinate 2) := by
  have hp₀ : expSlice .p none = 1 := by rw [expSlice_eq]; decide
  have hq₀ : expSlice .q none = 0 := by rw [expSlice_eq]; decide
  have hr₀ : expSlice .r none = 0 := by rw [expSlice_eq]; decide
  have hz₀ : expSlice .z none = 0 := by rw [expSlice_eq]; decide
  have hp : (fun j => expSlice .p (some j)) = 0 := by funext j; fin_cases j <;> rw [expSlice_eq] <;> decide
  have hq : (fun j => expSlice .q (some j)) = Pi.single 0 1 := by
    funext j; fin_cases j <;> rw [expSlice_eq] <;> decide
  have hr : (fun j => expSlice .r (some j)) = Pi.single 1 1 := by
    funext j; fin_cases j <;> rw [expSlice_eq] <;> decide
  have hz : (fun j => expSlice .z (some j)) = Pi.single 2 1 := by
    funext j; fin_cases j <;> rw [expSlice_eq] <;> decide
  rw [faceMap_X, faceMap_X, faceMap_X, faceMap_X, hp₀, hq₀, hr₀, hz₀, hp, hq, hr, hz]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem faceMap_C (x : ℂ) :
    faceMap (C x) = LaurentPolynomial.C (algebraMap ℂ ParameterTorus x) := by
  change sliceEquiv (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 x)) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  simp only [sliceEquiv, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single, map_zero]
  change AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single (0,0) x) = _
  rw [AddMonoidAlgebra.curryRingEquiv_single]
  rfl

local instance : IsDomain ParameterTorus := finiteTorus_isDomain 3

private def leading (κ : ℂ) : ParameterTorus :=
  algebraMap ℂ ParameterTorus κ * (facetParameterCoordinate 0 * facetParameterCoordinate 1)

private theorem leading_isUnit (κ : ℂ) (hκ : κ ≠ 0) : IsUnit (leading κ) :=
  ((isUnit_iff_ne_zero.mpr hκ).map (algebraMap ℂ ParameterTorus)).mul
    ((laurentMonomial_isUnit _).mul (laurentMonomial_isUnit _))

def binomialRoot (κ : ℂ) (hκ : κ ≠ 0) : ParameterTorus :=
  -(↑(leading_isUnit κ hκ).unit⁻¹ : ParameterTorus) * facetParameterCoordinate 2 ^ 2

theorem binomialRoot_ne_zero (κ : ℂ) (hκ : κ ≠ 0) : binomialRoot κ hκ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero _))
    (pow_ne_zero _ (laurentMonomial_isUnit (Pi.single (2 : Fin 3) 1)).ne_zero)

private def binomialQuotient (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) :
    (LaurentPolynomial ParameterTorus ⧸ Ideal.span {faceMap (exceptionalInitialAtRay κ δ f r₉)}) ≃+*
      Localization.Away (binomialRoot κ hκ) := by
  let U := (leading_isUnit κ hκ).unit
  let w := binomialRoot κ hκ
  let P : Polynomial ParameterTorus := Polynomial.X - Polynomial.C w
  have he : faceMap (exceptionalInitialAtRay κ δ f r₉) = P.toLaurent * LaurentPolynomial.C (U : ParameterTorus) := by
    rw [(lowerExceptionalInitials κ δ f).2.1]
    obtain ⟨hp,hq,hr,hz⟩ := binomialCoordinates
    simp only [P, Polynomial.toLaurent_X, Polynomial.toLaurent_C, cubicFaceMonomial,
      map_add, map_sub, map_mul, map_pow, faceMap_C, hp, hq, hr, hz]
    have hU : (↑U : ParameterTorus) = leading κ := (leading_isUnit κ hκ).unit_spec
    have hw : w * (↑U : ParameterTorus) = -facetParameterCoordinate 2 ^ 2 := by
      change (-(↑U⁻¹ : ParameterTorus) * _) * ↑U = _
      rw [mul_right_comm, neg_mul, Units.inv_mul, neg_one_mul]
    rw [sub_mul, ← map_mul, hw, map_neg, sub_neg_eq_add, hU]
    simp only [leading, map_mul, map_pow]
    ring
  have hI : (Ideal.span {faceMap (exceptionalInitialAtRay κ δ f r₉)} : Ideal (LaurentPolynomial ParameterTorus)) =
      Ideal.span {P.toLaurent} := by
    rw [he, Ideal.span_singleton_mul_right_unit (U.isUnit.map LaurentPolynomial.C)]
  exact (Ideal.quotEquivOfEq hI).trans (linearLaurentQuotientEquivAway w (binomialRoot_ne_zero κ hκ))

private def sliceTransport {r s : Fin 11} (h : r = s) : RaySliceRing r ≃+* RaySliceRing s := by
  subst s
  exact RingEquiv.refl _

private theorem sliceTransport_face {r s : Fin 11} (h : r = s)
    (hr : 5 ≤ r.val) (hs : 5 ≤ s.val) (F : MvPolynomial NewtonVariable ℂ) :
    sliceTransport h (normalizedFaceLaurentHom r hr F) = normalizedFaceLaurentHom s hs F := by
  subst s
  rfl

/-- The actual binomial exceptional orbit is integral and has the
rational function field in the three remaining coordinates. -/
theorem strictBinomialOrbit_fractionField (a : Fin 29) (i : Fin 5)
    (h : (chart a).point i = r₉) (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ j, d j) :
    IsDomain (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ∧
      Nonempty (FractionRing (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ≃+*
        FractionRing ParameterPolynomial) := by
  have ha : 5 ≤ ((chart a).point i).val := h.symm ▸ hr₉
  let e := (orbitLaurentSlice a i ha).trans ((sliceTransport h).trans sliceEquiv)
  let A := StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)
  let B := Localization.Away (binomialRoot κ hκ)
  let I := Ideal.span {toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))}
  let J := Ideal.span {faceMap (exceptionalInitialAtRay κ δ f r₉)}
  have hf : ∀ F, e (faceOrbitHom a i ha F) = faceMap F := by
    intro F
    simp only [e, RingEquiv.trans_apply, orbitLaurentSlice_face, sliceTransport_face h ha hr₉,
      faceMap, RingHom.comp_apply]
    rfl
  have hI : J = I.map e.toRingHom := by
    dsimp only [I,J]
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {e (toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)))}
    rw [strictOrbitLaurent_eq_normalizedFace κ δ f hκ ht G hG a i ha, map_mul, hf, h]
    symm
    apply Ideal.span_singleton_mul_left_unit
    exact (laurentMonomial_isUnit _).map e.toRingHom
  let k : A ≃+* B := (Ideal.quotientEquiv I J e hI).trans (binomialQuotient κ δ f hκ)
  let : IsDomain B := IsLocalization.Away.isDomain (S := B) (binomialRoot_ne_zero κ hκ)
  let : IsDomain A := k.injective.isDomain k.toRingHom
  exact ⟨inferInstance, ⟨(IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing B) k).trans
    (parameterAwayFractionField _ (binomialRoot_ne_zero κ hκ))⟩⟩

#print axioms strictBinomialOrbit_fractionField

end
end Mumford.Cubic.Toric
