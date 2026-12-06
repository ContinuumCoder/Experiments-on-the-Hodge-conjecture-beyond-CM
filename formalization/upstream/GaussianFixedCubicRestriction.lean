import MumfordUpstream.GaussianMarkedCubicRegular
import MumfordUpstream.GaussianCompactFibrePointSign
import MumfordUpstream.CubicAlgebraicInteriorCohomology
import MumfordUpstream.ProjectiveCommonMarkedResolution
import MumfordUpstream.ProjectiveCommonResolutionFromGraph
import MumfordUpstream.CubicAlgebraicProjectivePresentation
import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import Mumford.GaussianCubicBranchPivots

/-! The fourth cohomology of a compact Gaussian fibre restricts
through the intrinsic intersection cohomology of the actual cubic. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart Mumford.Betti
open CubicAmbientTopology CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : CS) := Basic.singularCohomology Q (schemeComplexPointsFunctor.obj X) 4
private abbrev res {X Y : CS} (f : X ⟶ Y) : H Y →ₗ[ℚ] H X :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (r : RootParameterCharacter)

private abbrev t := rootCubicParameter r
private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,t r)
private abbrev A := cubicCoefficientsAt p (t r)
private abbrev Z := cubicFamilyAlgebraicOver (A p r)
private abbrev T := Over.mk (pullback.snd _ _ : originalGaussianFibre p r ⟶ Spec (.of ℂ))

private abbrev M := Over.mk (pullback.snd _ _ ≫ fixedCubicAffineStructure p (t r) :
  markedCompactAffineChart p (t r) ⟶ Spec (.of ℂ))

abbrev fixedMarkedCubicIso : T p r ≅ M p r :=
  originalGaussianFibreCompactOverIso p hp (branchPlaneRows_entry_ne_zero p hp 0 2)
    (branchPlaneRows_entry_ne_zero p hp 1 2) (branchPlaneRows_determinantRatio_ne_zero p hp) r

variable (hJ : cubicProjectiveJacobianLocus (coefficients (q p r).rows (q p r).2) =
  range (movingSectionAmbientPoint (q p r).rows (q p r).2))

def gaussianFixedMarkedToRegular : T p r ⟶ movingCubicRegularOver (q p r) hJ :=
  (fixedMarkedCubicIso p hp r).hom ≫ markedCompactCubicToRegular p (t r) hp hJ

theorem gaussianFixedMarkedToRegular_compact :
    gaussianFixedMarkedToRegular p hp r hJ ≫ movingCubicRegularInclusion (q p r) hJ =
      (fixedMarkedCubicIso p hp r).hom ≫ markedCompactCubicOver p (t r) := by
  let a := (fixedMarkedCubicIso p hp r).hom
  let b := markedCompactCubicToRegular p (t r) hp hJ
  let i := movingCubicRegularInclusion (q p r) hJ
  exact (Category.assoc a b i).trans (congrArg (a ≫ ·) (markedCompactCubicToRegular_comp p (t r) hp hJ))

instance : IsOpenImmersion (gaussianFixedMarkedToRegular p hp r hJ).left := by
  let a := (fixedMarkedCubicIso p hp r).hom
  let b := markedCompactCubicToRegular p (t r) hp hJ
  let : IsIso a := inferInstanceAs (IsIso (fixedMarkedCubicIso p hp r).hom)
  let : IsIso a.left := inferInstanceAs (IsIso ((Over.forget _).map a))
  change IsOpenImmersion (a.left ≫ b.left)
  infer_instance

/-- Apply the projective decomposition theorem to the native common
open, compare the two proper modifications, and rewrite the result in
terms of the very same middle intersection group used for the odd Hodge
filtration calculation. -/
theorem gaussianFixedRestriction_range_le_cubicIH
    (decomp : IsolatedFourfoldDecompositionImage)
    (hZ : IsIntegral (Z p r).left)
    (hT : IsIntegral (T p r).left) (hAff : IsAffine (T p r).left)
    (W : Variety) (hW : W.complexDimension = 4) (v : T p r ⟶ W.toOver) [IsOpenImmersion v.left] :
    (res v).range ≤ ((res (gaussianFixedMarkedToRegular p hp r hJ)).comp
      (cubicIH4ToAlgebraicRegularBetti (q p r) hJ).hom).range := by
  let U := movingCubicRegularOver (q p r) hJ
  let i : U ⟶ Z p r := movingCubicRegularInclusion (q p r) hJ
  let k : T p r ⟶ U := gaussianFixedMarkedToRegular p hp r hJ
  let : IsIntegral (T p r).left := hT
  let : IsIntegral (Z p r).left := hZ
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion (gaussianFixedMarkedToRegular p hp r hJ).left)
  let : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (movingCubicRegularInclusion (q p r) hJ).left)
  let : IsOpenImmersion (k ≫ i).left := inferInstanceAs (IsOpenImmersion (k.left ≫ i.left))
  have hSm : Smooth (T p r).hom := by
    rw [← k.w]
    infer_instance
  have hProperZ : IsProper (Z p r).hom := cubicFamilyAlgebraicOver_proper (q p r)
  obtain ⟨PZ⟩ := cubicFamilyAlgebraicOver_projectivePresentation (A p r)
  obtain ⟨D,j,f,g,hj,hf,hg,hCF,hCG⟩ := projectiveCommonResolutionFromGraph
    (k ≫ i) v hT hAff hSm PZ W.presentation.projective inferInstance inferInstance
  let : IsOpenImmersion j.left := hj
  let : IsIntegral D.toOver.left := inferInstanceAs (IsIntegral D.carrier)
  obtain ⟨hη,hDeg⟩ := genericPoint_residueDegree_one_of_markedPullback j v g hCG
  have hd : g.left.residueDegree (genericPoint D.carrier) = 1 := hDeg
  have hn : 0 < g.left.residueDegree (genericPoint D.carrier) := hd.symm ▸ Nat.zero_lt_one
  have hD : D.complexDimension = 4 := (equal_complexDimension_of_degree g hη hn).trans hW
  exact range_le_cubicIH_on_commonOpen decomp i k hZ hProperZ inferInstance inferInstance
    (movingCubicRegularInclusion_points_compl_finite (q p r) hJ) inferInstance inferInstance
    D W hD hW f g j v hf hg hCF hCG hη (Nat.ne_of_gt hn) _ (cubicIH4ToAlgebraicRegularBetti_range (q p r) hJ)

#print axioms gaussianFixedRestriction_range_le_cubicIH

end
end MumfordUpstream.GaussianCompactCubicChart
