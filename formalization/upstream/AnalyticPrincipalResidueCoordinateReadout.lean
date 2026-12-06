import MumfordUpstream.AnalyticCartierPrincipalNormalContraction
import MumfordUpstream.AnalyticNormalCoordinateCovector
import MumfordUpstream.AnalyticChartHolomorphicPullback
import MumfordUpstream.AnalyticZariskiOpenEvaluationPullback

/-! The actual principal Cartier residue gives the same covector as
the ambient numerator on the positive normal and horizontal vectors. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance principalCoordinateStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance principalCoordinateStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (hI : Inv i.ker) (hT : Inv (i.ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap i))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ i.ker => U.U.1)))
  (U : CartierCrossingSectionChart Y i ⊤) (ht : U.c.t = 1)
  (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)

private abbrev W := preimageOpen (f i) V
private abbrev R := i ⁻¹ᵁ U.U.1
private abbrev hW := preimageOpen_le_analyticOpen Y (f i) U.U.1 V hV
private abbrev β (q : ℕ) := (cartierLogTargetIdealIso hI hT (Scheme.IdealSheafData.mul_top i.ker).symm (q+1)).hom
private abbrev ρ (q : ℕ) := M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
  (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i)).hom

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  (S : Opens (N × ℂ)) (T : Opens N) (h : Set.MapsTo (fun x : N => (x,(0 : ℂ))) T S)
  (eY : S → V) (eX : T → W i V)
  (hY : ContMDiff 𝓘(ℂ,N × ℂ) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞ eY)
  (hX : ContMDiff 𝓘(ℂ,N) 𝓘(ℂ,RegularSmoothness.NativeModel (X i)) ∞ eX)

private abbrev j := coordinateOpenMap (ContinuousLinearMap.inl ℂ N ℂ) T S h
private abbrev φ := analyticChartOpenEvaluation Y U.U.1 V hV S eY hY
private abbrev hφ := analyticChartOpenEvaluation_smooth Y U.U.1 V hV S eY hY
private abbrev F (q : ℕ) := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (X i))
  (schemeComplexPoints (X i)) (W i V) q
private abbrev G (q : ℕ) := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel Y)
  (schemeComplexPoints Y) V q

include ht in
theorem analyticPrincipalResidueCoordinateReadout
    (hComm : ∀ x, schemeComplexPoints.map (f i) (eX x).val = (eY (j S T h x)).val)
    (hCoord : ∀ z : S, φ i U V hV S eY hY U.c.g z = z.val.2)
    (q : ℕ) (x : T) (v : Fin q → N)
    (w : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :
    let a := analyticUnitOnZariskiOpen Y U.U.1 V hV (U.principalChart.sections hI (q+1) w)
    let r := M.map (L.map (β i hI hT q)) ≫ ρ i hT hD hE hB hA q
    let z := j S T h x
    holomorphicFormPointEvaluation q x (fun k => (OpenEquivalence.openTangentEquiv x).symm (v k))
      (HolomorphicPullback.pullback eX hX q ((F i V q).inv (r.hom.app (op V) a))) =
    holomorphicFormPointEvaluation (q+1) z
      (fun k => (OpenEquivalence.openTangentEquiv z).symm (Fin.cons (α := fun _ => N × ℂ) (0,1) (fun j => (v j,0)) k))
      (HolomorphicPullback.pullback eY hY (q+1)
        ((G V (q+1)).inv (closedOrdinaryUnitReadout (X := Y) (q+1) U.U.1 V hV
          (nativeExteriorSection Y (q+1) U.U.1 w.val)))) := by
  intro a r z
  let J := j S T h
  let v' := fun k => (OpenEquivalence.openTangentEquiv x).symm (v k)
  let n := (OpenEquivalence.openTangentEquiv z).symm ((0,1) : N × ℂ)
  have hj := Holomorphic.contMDiff_real_of_complex (coordinateOpenMap_contMDiff (ContinuousLinearMap.inl ℂ N ℂ) T S h)
  have hh := analyticChartOpenEvaluation_pullback (f i) U.U.1 hV (hW i U V hV)
    S T eY eX hY hX J hComm
  have hN := functionCovector_normalChart_eq S (φ i U V hV S eY hY)
    (analyticChartOpenEvaluation_holomorphic Y U.U.1 V hV S eY hY) U.c.g hCoord z ((0,1) : N × ℂ)
  have hR := analyticCartierOrdinaryResidue_principalNormalContraction i hI hT hD q hB hE hA
    U ht V hV S T eY eX hY hX J hj hh x v' n hN w
  have hA' := closedOrdinaryUnitReadout_chart_point Y U.U.1 V hV (q+1) S eY hY z
    (fun k => (OpenEquivalence.openTangentEquiv z).symm (Fin.cons (α := fun _ => N × ℂ) (0,1) (fun j => (v j,0)) k)) w.val
  have hV' : (Fin.cons n (fun k => mfderiv 𝓘(ℝ,N) 𝓘(ℝ,N × ℂ) J x (v' k))) =
      (fun k => (OpenEquivalence.openTangentEquiv z).symm (Fin.cons (α := fun _ => N × ℂ) (0,1) (fun j => (v j,0)) k)) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    exact coordinateOpenMap_tangent_apply (ContinuousLinearMap.inl ℂ N ℂ) T S h x (v j)
  let P := fun v₀ => smoothExteriorAt (φ i U V hV S eY hY) (hφ i U V hV S eY hY) (q+1) z v₀ w.val
  exact hR.trans ((congrArg P hV').trans hA'.symm)

#print axioms analyticPrincipalResidueCoordinateReadout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
