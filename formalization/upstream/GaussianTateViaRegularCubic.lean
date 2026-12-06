import MumfordUpstream.GaussianMarkedCubicResolution
import MumfordUpstream.ProjectiveTateLefschetzPolarization
import MumfordUpstream.CubicRegularOddTate
import MumfordUpstream.CubicCompactInteriorOddTate
import MumfordUpstream.ProjectiveCommonOddTate
import MumfordUpstream.GaussianCofiniteTateFibres

/-! The Tate quotient on a Gaussian fibre can be checked on the
equivariant projective resolution of the entire regular cubic. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CubicWitnessIrreducible
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g) := by
  simp only [res,Functor.map_comp,Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp]

private theorem res_comm_of_analytic_square {X Y : CS} (v : X ⟶ Y) (s : X ⟶ X) (t : Y ⟶ Y)
    (h : schemeComplexPointsFunctor.map s ≫ schemeComplexPointsFunctor.map v =
      schemeComplexPointsFunctor.map v ≫ schemeComplexPointsFunctor.map t) :
    (res v).comp (res t) = (res s).comp (res v) := by
  have hA := congrArg (fun f => Functor.singularCohomologyPullback Q f 4) h.symm
  simpa only [Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom hA

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (c : ℂ)
  (r : RootParameterCharacter) (hr : rootOriginalCharacter r puncturedParameterCoordinate = c)

private abbrev A := cubicCoefficientsAt p (rootCubicParameter r)
private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,rootCubicParameter r)
private abbrev T := originalGaussianFibreOver p r
private abbrev σ := originalGaussianFibreSignOver p r

theorem gaussianSmoothFibreOddRestriction_tate_of_oddIHRestriction
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (A r (p := p)) =
      range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2))
    (hCub : IsIntegral (cubicDivisorScheme (A r (p := p))))
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hLift : ∀ (W : Variety) (_hW : W.complexDimension = 4)
      (u : movingCubicRegularOver (q r (p := p)) hJ ⟶ W.toOver)
      [IsOpenImmersion u.left] [Nonempty (movingCubicRegularOver (q r (p := p)) hJ).left],
      PurePolarization (projectiveBettiPure W 4 (by decide)) →
      ∀ x, cubicFamilyIH4Sign (q r (p := p)) x = -x →
        (cubicIH4ToAlgebraicRegularBetti (q r (p := p)) hJ).hom x ∈
          (W.rationalHodgeClasses 2).map (res u))
    (polarize : RationallyConnectedFourfoldMiddlePolarization)
    (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianSmoothFibreOddRestriction Y c r hr M) = ⊤ := by
  let Q := q r (p := p)
  let U := movingCubicRegularOver Q hJ
  let k := gaussianFixedMarkedToRegular p hp r hJ
  let v := gaussianOriginalFibreToSmooth Y c r hr M
  let a := gaussianSmoothFibreSign Y c M
  let t := movingCubicRegularAlgebraicSign Q hJ
  let s := σ r (p := p)
  let hI : IsIntegral (T r (p := p)).left := gaussianOriginalMarkedFibre_isIntegral p r (hr.symm ▸ hc)
  have hA : IsAffine (T r (p := p)).left := by
    change IsAffine (originalGaussianFibre p r)
    unfold originalGaussianFibre
    infer_instance
  have hS : Smooth (T r (p := p)).hom := by rw [← k.w]; infer_instance
  obtain ⟨W,u,d,hu,hW,hRC,hd,hs⟩ := exists_gaussianMarkedCubicResolution p hp r hJ hCub hI
    M.F M.dimension M.rationallyConnected v
  let : IsOpenImmersion u.left := hu
  let : IsIntegral (cubicFamilyAlgebraicOver (coefficients Q.rows Q.2)).left := hCub
  let : Nonempty U.left := movingCubicRegularOver_nonempty Q hJ
  obtain ⟨⟨P⟩,hOff⟩ := polarize W hW hRC
  have hT := cubicRegularOddRestrictionTate_of_oddIHRestriction Q hJ W hW u d hd hs loc (hLift W hW u P) P hOff
  have hY := oddRestrictionTate_comp u k d (W.rationalHodgeClasses 2) hT
  let y := k ≫ u
  let : IsOpenImmersion y.left := inferInstanceAs (IsOpenImmersion (k.left ≫ u.left))
  have ha : (res v).comp (res a) = (res s).comp (res v) := by
    rw [← res_comp,← res_comp,gaussianOriginalFibreToSmooth_sign Y c r hr M]
  have hb : (res y).comp (res d) = (res s).comp (res y) := by
    apply res_comm_of_analytic_square
    change schemeComplexPointsFunctor.map s ≫ schemeComplexPointsFunctor.map (k ≫ u) =
      schemeComplexPointsFunctor.map (k ≫ u) ≫ schemeComplexPointsFunctor.map d
    have hU := congrArg (fun f : U ⟶ W.toOver => schemeComplexPointsFunctor.map f) hs
    simp only [Functor.map_comp] at hU
    rw [Functor.map_comp,← Category.assoc,gaussianFixedMarkedToRegular_analytifiedSign p hp r hJ,
      Category.assoc,← hU,Category.assoc]
  exact oddRestrictionTate_of_commonAffineOpen v y hI hA hS M.dimension hW a d s ha hb hY

theorem gaussianSmoothFibreOddRestriction_tate_of_regularCubic
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (A r (p := p)) =
      range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2))
    (hCub : IsIntegral (cubicDivisorScheme (A r (p := p))))
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hType : ∀ x, cubicFamilyIH4Sign (q r (p := p)) x = -x →
      x ∈ (cubicFamilyHodgeOfSaito H (q r (p := p))).hodgeClasses 2)
    (polarize : RationallyConnectedFourfoldMiddlePolarization) (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianSmoothFibreOddRestriction Y c r hr M) = ⊤ := by
  refine gaussianSmoothFibreOddRestriction_tate_of_oddIHRestriction Y c r hr hp hc hJ hCub loc ?_ polarize M
  intro W hW u _ _ _ x hx
  exact cubicSaitoHodgeClass_mem_compactRestriction (q r (p := p)) hJ W hW u H saito hCub x (hType x hx)

/-- Transfer from a certified root parameter to the actual Gaussian fibre. -/
private theorem gaussianActualFibreOddRestriction_of_root
    (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
      range (movingSectionAmbientPoint (gaussianCubicParameter p c).rows (gaussianCubicParameter p c).2))
    (hCub : IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))))
    (M : GaussianSmoothFibre Y c)
    (hLift : ∀ (r : RootParameterCharacter) (hr : rootOriginalCharacter r puncturedParameterCoordinate = c),
      q r (p := p) = gaussianCubicParameter p c →
      cubicProjectiveJacobianLocus (A r (p := p)) =
        range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2) →
      IsIntegral (cubicDivisorScheme (A r (p := p))) →
      (M.F.rationalHodgeClasses 2).map (gaussianSmoothFibreOddRestriction Y c r hr M) = ⊤) :
    (M.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c M) = ⊤ := by
  obtain ⟨r,hr,hγ⟩ := exists_gaussianCubicRootParameter p c hc
  change rootCubicParameter r = c ^ 2 at hγ
  have hEq : q r (p := p) = gaussianCubicParameter p c :=
    congrArg ((branchPlaneRows p).entries, ·) hγ
  have hJ' : cubicProjectiveJacobianLocus (A r (p := p)) =
      range (movingSectionAmbientPoint (q r (p := p)).rows (q r (p := p)).2) := by
    change cubicProjectiveJacobianLocus (cubicCoefficientsAt p (rootCubicParameter r)) =
      range (movingSectionAmbientPoint (branchPlaneRows p) (rootCubicParameter r))
    rw [hγ]
    exact hJ
  have hCub' : IsIntegral (cubicDivisorScheme (A r (p := p))) := by
    change IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (rootCubicParameter r)))
    rwa [hγ]
  apply gaussianActualFibreOddRestriction_map_hodgeClasses Y c r hr M
  exact hLift r hr hEq hJ' hCub'

/-- The cubic parameter is the square of the parameter of the actual
Gaussian fibre. -/
theorem gaussianActualFibreOddRestriction_tate_via_regularCubic
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
      range (movingSectionAmbientPoint (gaussianCubicParameter p c).rows (gaussianCubicParameter p c).2))
    (hCub : IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))))
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hType : ∀ x, cubicFamilyIH4Sign (gaussianCubicParameter p c) x = -x →
      x ∈ (cubicFamilyHodgeOfSaito H (gaussianCubicParameter p c)).hodgeClasses 2)
    (polarize : RationallyConnectedFourfoldMiddlePolarization) (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c M) = ⊤ := by
  apply gaussianActualFibreOddRestriction_of_root Y c hc hJ hCub M
  intro r hr hEq hJ' hCub'
  refine gaussianSmoothFibreOddRestriction_tate_of_regularCubic Y c r hr hp hc hJ' hCub'
    H saito loc ?_ polarize M
  rwa [hEq]

/-- The Tate type in the native cubic realization supplies the entire
odd restriction quotient of the actual Gaussian fibre. -/
theorem gaussianActualFibreOddRestriction_tate_via_nativeInterior
    (hp : Function.Injective p) (hc : c ≠ 0)
    (hJ : cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
      range (movingSectionAmbientPoint (gaussianCubicParameter p c).rows (gaussianCubicParameter p c).2))
    (hCub : IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))))
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (hTate : CubicNativeOddTate (gaussianCubicParameter p c))
    (polarize : RationallyConnectedFourfoldMiddlePolarization) (M : GaussianSmoothFibre Y c) :
    (M.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c M) = ⊤ := by
  apply gaussianActualFibreOddRestriction_of_root Y c hc hJ hCub M
  intro r hr hEq hJ' hCub'
  let q' := q r (p := p)
  have hTate' : CubicNativeOddTate q' := by
    change CubicNativeOddTate (q r (p := p))
    rwa [hEq]
  let : IsIntegral (cubicFamilyAlgebraicOver (coefficients q'.rows q'.2)).left := hCub'
  let : Nonempty (movingCubicRegularOver q' hJ').left := movingCubicRegularOver_nonempty q' hJ'
  let : IsIntegral (movingCubicRegularOver q' hJ').left :=
    isIntegral_of_isOpenImmersion (movingCubicRegularInclusion q' hJ').left
  refine gaussianSmoothFibreOddRestriction_tate_of_oddIHRestriction Y c r hr hp hc hJ' hCub' loc ?_ polarize M
  intro W hW u _ _ P x hx
  obtain ⟨G,hG,hLift⟩ := exists_cubicCompactInteriorPure q' hJ' loc W hW u P
  exact hLift ⟨x,cubicNativeOddTate_of_realization q' hJ' loc hTate' W hW u hG x hx,rfl⟩

#print axioms gaussianSmoothFibreOddRestriction_tate_of_regularCubic
#print axioms gaussianActualFibreOddRestriction_tate_via_regularCubic
#print axioms gaussianActualFibreOddRestriction_tate_via_nativeInterior

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
