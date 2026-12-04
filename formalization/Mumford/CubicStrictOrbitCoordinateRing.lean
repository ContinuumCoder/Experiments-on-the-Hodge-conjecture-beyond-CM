import Mumford.CubicFacetRationalOrbit
import Mumford.PrincipalQuotientLocalization

/-! The quotient of the strict-transform chart by one boundary
coordinate, followed by inversion of the other coordinates, has the
literal Laurent orbit ring used in the Newton calculation. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.PrincipalQuotientLocalization

noncomputable section

set_option maxHeartbeats 2100000

private abbrev Other (i : Fin 5) := {j : Fin 5 // j ≠ i}
private abbrev Chart := MvPolynomial (Fin 5) ℂ
private abbrev Boundary (i : Fin 5) := MvPolynomial (Other i) ℂ

def restrictBoundaryCoordinate (i : Fin 5) : Chart →+* Boundary i :=
  eval₂Hom C (fun j => if h : j ≠ i then X ⟨j,h⟩ else 0)

private abbrev includeBoundaryCoordinate (i : Fin 5) : Boundary i →+* Chart :=
  (rename (R := ℂ) Subtype.val).toRingHom

@[simp] private theorem restrictBoundary_X (i j : Fin 5) :
    restrictBoundaryCoordinate i (X j) = if h : j ≠ i then X ⟨j,h⟩ else 0 := by
  simp [restrictBoundaryCoordinate]

@[simp] private theorem restrictBoundary_C (i : Fin 5) (c : ℂ) :
    restrictBoundaryCoordinate i (C c) = C c := by simp [restrictBoundaryCoordinate]

private theorem restrict_include (i : Fin 5) :
    (restrictBoundaryCoordinate i).comp (includeBoundaryCoordinate i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro j
    simp [j.property]

private theorem toOrbitLaurent_eq_after_boundary (i : Fin 5) :
    toOrbitLaurent i = polynomialToCoordinateTorus.comp (restrictBoundaryCoordinate i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, restrictBoundary_C, polynomialToCoordinateTorus_C, toOrbitLaurent, eval₂Hom_C]
    rfl
  · intro j
    by_cases hj : j = i
    · simp [hj,toOrbitLaurent_X,restrictBoundary_X]
    · simp [hj,toOrbitLaurent_X,restrictBoundary_X]

def strictBoundaryIdeal (i : Fin 5) (P : Chart) : Ideal Chart := Ideal.span {X i, P}

def strictBoundaryDenominator (i : Fin 5) : Chart := ∏ j : Other i, X j.val

private theorem restrictBoundary_denominator (i : Fin 5) :
    restrictBoundaryCoordinate i (strictBoundaryDenominator i) = coordinateTorusDenominator := by
  simp only [strictBoundaryDenominator, coordinateTorusDenominator, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [restrictBoundary_X, dite_eq_left j.property]

/-- The actual chart equation and its selected boundary coordinate
cut out the restriction of that equation to a four-dimensional affine space. -/
def strictBoundaryQuotientEquiv (i : Fin 5) (P : Chart) :
    Chart ⧸ strictBoundaryIdeal i P ≃+* PrincipalQuotient (restrictBoundaryCoordinate i P) := by
  let I := strictBoundaryIdeal i P
  let J := Ideal.span {restrictBoundaryCoordinate i P}
  let qA : Chart →+* Chart ⧸ I := Ideal.Quotient.mk _
  let qB : Boundary i →+* Boundary i ⧸ J := Ideal.Quotient.mk _
  let δ := restrictBoundaryCoordinate i
  let ρ := includeBoundaryCoordinate i
  have hX : qA (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by
    change X i ∈ ({X i,P} : Set Chart)
    simp))
  have hP : qA P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by
    simp))
  have hQA : (qA.comp ρ).comp δ = qA := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [δ,ρ]
    · intro j
      by_cases h : j = i
      · simp [h,δ,ρ,hX]
      · simp [h,δ,ρ]
  have hI : I ≤ J.comap δ := by
    apply Ideal.span_le.mpr
    intro g hg
    change g ∈ ({X i,P} : Set Chart) at hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · change δ (X i) ∈ J
      simp [δ]
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact Ideal.subset_span (Set.mem_singleton _)
  have hJ : J ≤ RingHom.ker (qA.comp ρ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change ((qA.comp ρ).comp δ) P = 0
    rw [hQA]
    exact hP
  let AtoB := Ideal.quotientMap J δ hI
  let BtoA := Ideal.Quotient.lift J (qA.comp ρ) hJ
  have hAB : AtoB.comp BtoA = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change qB (δ (ρ f)) = qB f
    exact congrArg qB (RingHom.congr_fun (restrict_include i) f)
  have hBA : BtoA.comp AtoB = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change ((qA.comp ρ).comp δ) f = qA f
    exact RingHom.congr_fun hQA f
  exact RingEquiv.ofRingHom AtoB BtoA hAB hBA

@[simp] theorem strictBoundaryQuotientEquiv_mk (i : Fin 5) (P f : Chart) :
    strictBoundaryQuotientEquiv i P (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (restrictBoundaryCoordinate i f) :=
  rfl

/-- The open part of the actual boundary slice is obtained by cutting
by the strict equation, setting this coordinate to zero, and inverting
the product of the remaining coordinates. -/
def strictChartOrbitRingEquiv (a : Fin 29) (i : Fin 5) (F : MvPolynomial NewtonVariable ℂ) :
    Localization.Away ((Ideal.Quotient.mk (strictBoundaryIdeal i (strictPolynomial a F)))
      (strictBoundaryDenominator i)) ≃+* StrictFacetOrbit a i F := by
  let P := strictPolynomial a F
  let e := strictBoundaryQuotientEquiv i P
  let f := restrictBoundaryCoordinate i P
  let d : Boundary i := coordinateTorusDenominator
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have he : e (Ideal.Quotient.mk _ (strictBoundaryDenominator i)) = q d := by
    rw [strictBoundaryQuotientEquiv_mk, restrictBoundary_denominator]
  let d₀ := Ideal.Quotient.mk (strictBoundaryIdeal i P) (strictBoundaryDenominator i)
  have hd₀ : (Submonoid.powers d₀).map e.toMonoidHom = Submonoid.powers (q d) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers he
  let e₁ : Localization.Away d₀ ≃+* Localization.Away (q d) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers d₀) (T := Submonoid.powers (q d))
      (Localization.Away d₀) (Localization.Away (q d)) e hd₀
  letI : Algebra (Boundary i) (CoordinateTorus (Other i)) := polynomialToCoordinateTorus.toAlgebra
  let : IsLocalization.Away d (CoordinateTorus (Other i)) := coordinateTorus_isLocalization
  let A := PrincipalQuotient (polynomialToCoordinateTorus f)
  letI : Algebra (PrincipalQuotient f) A := (principalQuotientMap f).toAlgebra
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => X_ne_zero j)
  let : IsLocalization.Away (q d) A := principalQuotientMap_isLocalization d f hd
  have hP : polynomialToCoordinateTorus f = toOrbitLaurent i P :=
    (RingHom.congr_fun (toOrbitLaurent_eq_after_boundary i) P).symm
  exact e₁.trans ((IsLocalization.algEquiv (Submonoid.powers (q d)) (Localization.Away (q d)) A).toRingEquiv.trans
    (Ideal.quotEquivOfEq (congrArg (fun z => Ideal.span {z}) hP)))

#print axioms strictChartOrbitRingEquiv

end
end Mumford.Cubic.Toric
