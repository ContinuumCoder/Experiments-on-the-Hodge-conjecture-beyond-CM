import MumfordUpstream.ProjectiveIntersectionHodgeRestriction
import MumfordUpstream.GaussianCofiniteCubicFibres
import MumfordUpstream.GaussianSmoothFibreMarkedMaps
import MumfordUpstream.GaussianFixedIHRestrictionDeck

/-! The Tate quotient for the precise smooth Gaussian fibre used in the
relative Hilbert-scheme argument. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford (oddRestrictionQuotient)
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicWitnessIrreducible
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H4 (X : CS) := Basic.singularCohomology Q (schemeComplexPointsFunctor.obj X) 4
private abbrev res {X Y : CS} (f : X ⟶ Y) : H4 Y →ₗ[ℚ] H4 X :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g) := by
  simp only [res,Functor.map_comp,Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp]

private theorem res_iso_injective {X Y : CS} (a : X ≅ Y) : Function.Injective (res a.hom) := by
  have hleft : Function.LeftInverse (res a.inv) (res a.hom) := by
    intro x
    change ((res a.inv).comp (res a.hom)) x = x
    rw [← res_comp,a.inv_hom_id]
    change (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map (𝟙 Y)) 4).hom x = x
    have hId := schemeComplexPointsFunctor.map_id Y
    rw [hId]
    exact ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q _ 4) x
  exact hleft.injective

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (c : ℂ) (r : RootParameterCharacter)
  (hr : rootOriginalCharacter r puncturedParameterCoordinate = c)

private abbrev C := cubicCoefficientsAt p (rootCubicParameter r)
private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,rootCubicParameter r)
private abbrev O := originalGaussianFibreOver p r

abbrev gaussianSmoothFibreOddRestriction (M : GaussianSmoothFibre Y c) :=
  oddRestrictionQuotient (res (gaussianSmoothFibreSign Y c M))
    (res (gaussianOriginalFibreToSmooth Y c r hr M))

theorem gaussianSmoothFibreOddRestriction_map_hodgeClasses
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (C r (p := p)) = range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2))
    (hCub : IsIntegral (cubicDivisorScheme (C r (p := p))))
    (H : AbsoluteIntersectionHodgeReadout) (D : DeligneSmoothWeightFour)
    (saito : SaitoProjectiveIntersectionRestriction H D)
    (resolve : ProjectiveCommonMarkedResolution) (decomp : IsolatedFourfoldDecompositionImage)
    (hType : ∀ x, cubicFamilyIH4Sign (q r (p := p)) x = -x →
      x ∈ (cubicFamilyHodgeOfSaito H (q r (p := p))).hodgeClasses 2)
    (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianSmoothFibreOddRestriction Y c r hr M) = ⊤ := by
  let q' := q r (p := p)
  let U := movingCubicRegularOver q' hJ
  let v := gaussianFixedMarkedToRegular p hp r hJ
  let W := M.F
  let j := gaussianOriginalFibreToSmooth Y c r hr M
  let d := gaussianSmoothFibreSign Y c M
  have hSm : Smooth (O r (p := p)).hom := by
    rw [← v.w]
    infer_instance
  have hFit : LocallyOfFiniteType (O r (p := p)).hom := by
    rw [← v.w]
    infer_instance
  let a := D.smooth (O r (p := p)) hSm hFit
  let b := D.smooth U (movingCubicRegularOver_smooth q' hJ) inferInstance
  let Hc := cubicFamilyHodgeOfSaito H q'
  have hC : (Hc.hodgeClasses 2).map (cubicIH4ToAlgebraicRegularBetti q' hJ).hom ≤
      (D.model U b).hodgeClasses :=
    cubicAlgebraicRegularBetti_hodgeClasses_map q' hJ H D saito hCub b
  have hPreserve : ∀ x ∈ Hc.hodgeClasses 2,
      gaussianFixedIHRestriction p hp r hJ x ∈ (D.model _ a).hodgeClasses := by
    intro x hx
    have hx' : (cubicIH4ToAlgebraicRegularBetti q' hJ).hom x ∈ (D.model U b).hodgeClasses :=
      hC ⟨x,hx,rfl⟩
    exact D.functorial a b v ⟨_,hx',rfl⟩
  have hI : IsIntegral (O r (p := p)).left := gaussianOriginalMarkedFibre_isIntegral p r (hr.symm ▸ hc)
  have hA : IsAffine (O r (p := p)).left := by
    change IsAffine (originalGaussianFibre p r)
    unfold originalGaussianFibre
    infer_instance
  exact gaussianFixedOddQuotient_hodgeLifts p hp r hJ resolve decomp hCub hI hA W M.dimension j d
    (gaussianSmoothFibreSign_sq Y c M) (gaussianOriginalFibreToSmooth_sign Y c r hr M)
    (gaussianFixedIHRestriction_deck p hp r hJ) Hc hType
    (D.model _ a).hodgeClasses hPreserve (D.compactLift W a j)

abbrev gaussianActualFibreOddSpace (M : GaussianSmoothFibre Y c) :=
  ((res (gaussianSmoothFibreOpen Y c M)).comp
    (Mumford.rationalOddPart (res (gaussianSmoothFibreSign Y c M)))).range

abbrev gaussianActualFibreOddRestriction (M : GaussianSmoothFibre Y c) :
    M.F.rationalCohomology 4 →ₗ[ℚ] gaussianActualFibreOddSpace Y c M :=
  oddRestrictionQuotient (res (gaussianSmoothFibreSign Y c M)) (res (gaussianSmoothFibreOpen Y c M))

/-- Transport surjectivity of the Hodge classes along the normalized
chart isomorphism, keeping the exact quotient on the compact model's
own fibre open. -/
theorem gaussianActualFibreOddRestriction_map_hodgeClasses (M : GaussianSmoothFibre Y c)
    (h : (M.F.rationalHodgeClasses 2).map (gaussianSmoothFibreOddRestriction Y c r hr M) = ⊤) :
    (M.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c M) = ⊤ := by
  let f := gaussianActualFibreOddRestriction Y c M
  let g := gaussianSmoothFibreOddRestriction Y c r hr M
  let e := gaussianOriginalToMarkedFibre Y c r hr
  have he (x : M.F.rationalCohomology 4) : (g x).val = res e.hom (f x).val := by
    change res (e.hom ≫ gaussianSmoothFibreOpen Y c M) _ = _
    rw [res_comp]
    rfl
  apply top_unique
  intro a _
  obtain ⟨x,hx⟩ := a.property
  have hx' : f x = a := Subtype.ext hx
  have hg : g x ∈ (M.F.rationalHodgeClasses 2).map g := by rw [h]; trivial
  obtain ⟨b,hb,hbx⟩ := hg
  refine ⟨b,hb,?_⟩
  change f b = a
  rw [← hx']
  apply Subtype.ext
  apply res_iso_injective e
  rw [← he,← he,hbx]

/-- The same original parameter indexes both the actual smooth fibre
and the certified cubic, whose coordinate in the chart is its square. -/
theorem gaussianActualFibreOddRestriction_map_hodgeClasses_of_cubic
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
      range (movingSectionAmbientPoint (gaussianCubicParameter p c).rows (gaussianCubicParameter p c).2))
    (hCub : IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))))
    (H : AbsoluteIntersectionHodgeReadout) (D : DeligneSmoothWeightFour)
    (saito : SaitoProjectiveIntersectionRestriction H D)
    (resolve : ProjectiveCommonMarkedResolution) (decomp : IsolatedFourfoldDecompositionImage)
    (hType : ∀ x, cubicFamilyIH4Sign (gaussianCubicParameter p c) x = -x →
      x ∈ (cubicFamilyHodgeOfSaito H (gaussianCubicParameter p c)).hodgeClasses 2)
    (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c M) = ⊤ := by
  obtain ⟨r,hr,hγ⟩ := exists_gaussianCubicRootParameter p c hc
  change rootCubicParameter r = c ^ 2 at hγ
  have hEq : q r (p := p) = gaussianCubicParameter p c := congrArg ((branchPlaneRows p).entries, ·) hγ
  have hJ' : cubicProjectiveJacobianLocus (C r (p := p)) =
      range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2) := by
    change cubicProjectiveJacobianLocus (cubicCoefficientsAt p (rootCubicParameter r)) =
      range (movingSectionAmbientPoint (branchPlaneRows p) (rootCubicParameter r))
    rw [hγ]
    exact hJ
  have hCub' : IsIntegral (cubicDivisorScheme (C r (p := p))) := by
    change IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (rootCubicParameter r)))
    rwa [hγ]
  have hType' : ∀ x, cubicFamilyIH4Sign (q r (p := p)) x = -x →
      x ∈ (cubicFamilyHodgeOfSaito H (q r (p := p))).hodgeClasses 2 := by
    rw [hEq]
    exact hType
  apply gaussianActualFibreOddRestriction_map_hodgeClasses Y c r hr M
  exact gaussianSmoothFibreOddRestriction_map_hodgeClasses Y c r hr hp hc hJ' hCub' H D
    saito resolve decomp hType' M

#print axioms gaussianSmoothFibreOddRestriction_map_hodgeClasses
#print axioms gaussianActualFibreOddRestriction_map_hodgeClasses
#print axioms gaussianActualFibreOddRestriction_map_hodgeClasses_of_cubic

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
