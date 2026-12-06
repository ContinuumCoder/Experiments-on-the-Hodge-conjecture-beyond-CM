import MumfordUpstream.CubicResolvedIntersectionSelection
import MumfordUpstream.GaussianFixedCubicRestriction
import MumfordUpstream.ProjectiveRationalConnectednessBirational
import MumfordUpstream.GaussianFixedRegularSign

/-! The regular cubic is compactified by an equivariant projective
resolution birational to the marked smooth Gaussian fibre. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (r : RootParameterCharacter)

private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,rootCubicParameter r)
private abbrev A := coefficients (q p r).rows (q p r).2
private abbrev Z := cubicFamilyAlgebraicOver (A p r)
private abbrev T := originalGaussianFibreOver p r
private abbrev σ := originalGaussianFibreSignOver p r

variable (hJ : cubicProjectiveJacobianLocus (A p r) =
  range (movingSectionAmbientPoint (q p r).rows (q p r).2))

private abbrev U := movingCubicRegularOver (q p r) hJ
private abbrev k := gaussianFixedMarkedToRegular p hp r hJ
private abbrev τ := movingCubicRegularAlgebraicSign (q p r) hJ

theorem gaussianFixedMarkedToRegular_analytifiedSign :
    schemeComplexPointsFunctor.map (σ p r) ≫ schemeComplexPointsFunctor.map (k p hp r hJ) =
      schemeComplexPointsFunctor.map (k p hp r hJ) ≫ schemeComplexPointsFunctor.map (τ p r hJ) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  have eq := movingCubicRegularAlgebraicSign_points (q p r) hJ
  change schemeComplexPoints.map (k p hp r hJ)
      (schemeComplexPoints.map (σ p r) x) =
    schemeComplexPoints.map (τ p r hJ) (schemeComplexPoints.map (k p hp r hJ) x)
  rw [eq]
  exact gaussianFixedMarkedToRegular_sign p hp r hJ x

include hp in
theorem exists_gaussianMarkedCubicResolution
    (hZ : IsIntegral (Z p r).left) (hT : IsIntegral (T p r).left)
    (W : Variety) (hW : W.complexDimension = 4) (hRC : RationallyConnected W)
    (v : T p r ⟶ W.toOver) [IsOpenImmersion v.left] :
    ∃ (V : Variety) (u : U p r hJ ⟶ V.toOver) (d : V.toOver ⟶ V.toOver),
      IsOpenImmersion u.left ∧ V.complexDimension = 4 ∧ RationallyConnected V ∧
      d ≫ d = 𝟙 _ ∧ u ≫ d = τ p r hJ ≫ u := by
  let : IsIntegral (Z p r).left := hZ
  let : IsIntegral (T p r).left := hT
  let : Nonempty (U p r hJ).left := movingCubicRegularOver_nonempty (q p r) hJ
  obtain ⟨V,f,u,d,hf,hu,hDim,hpb,hd,hs,hSNC⟩ :=
    exists_cubicRegularProjectiveResolution (q p r) hJ
  let : IsOpenImmersion u.left := hu
  have hVdim := hDim.trans (cubicDimension_of_markedFourfold (q p r) hJ (k p hp r hJ) W v hW)
  let y := k p hp r hJ ≫ u
  have hy : IsOpenImmersion y.left :=
    inferInstanceAs (IsOpenImmersion ((k p hp r hJ).left ≫ u.left))
  have hVRC := rationallyConnected_of_commonNonemptyOpen hRC
    ⟨T p r,inferInstance,v,y,inferInstance,hy⟩
  exact ⟨V,u,d,hu,hVdim,hVRC,hd,hs⟩

#print axioms gaussianFixedMarkedToRegular_analytifiedSign
#print axioms exists_gaussianMarkedCubicResolution

end
end MumfordUpstream.GaussianCompactCubicChart
