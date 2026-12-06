import MumfordUpstream.AnalyticPrincipalResidueOnChart
import MumfordUpstream.AnalyticPrincipalResidueCoordinateReadout
import MumfordUpstream.AnalyticResidueSectionReadoutExtension
import MumfordUpstream.CartesianHolomorphicPointTransport
import MumfordUpstream.AnalyticExteriorFromSpecUnits
import MumfordUpstream.AffineAnalyticPrincipalNumeratorReadout
import MumfordUpstream.AnalyticFromSpecSectionEvaluation
import MumfordUpstream.AnalyticOpenComplementChart

/-! On the actual affine chart of a smooth divisor, the analytic
Cartier residue is normal contraction of the holomorphic numerator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.AnalyticOpenComplementChart
open MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth sectionAlgebra

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D₀ : Scheme.{0}} (i : D₀ ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D₀] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev j : X i ⟶ Y := Over.homMk i rfl
local instance chartComparisonDivisorIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D₀)
local instance chartComparisonDivisorSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X

variable (hI : Inv i.ker) (hT : Inv (i.ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap i))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ i.ker => U.U.1)))
  (U : CartierCrossingSectionChart Y i ⊤) (ht : U.c.t = 1)

private abbrev A := Γ(Y.left,U.U.1)
private abbrev Z := affineComplexScheme (A i U)
private abbrev D := affineComplexScheme (hypersurfaceRing U.c.g)
private abbrev f := U.ambientOpenMap
private abbrev w := U.closedOpenMap
private abbrev k : D i U ⟶ Z i U := affinePrincipalDivisorMap (A i U) U.c.g
private abbrev h := U.closedOpenMap_cartesian

variable [IsIntegral (Z i U).left] [Smooth (Z i U).hom] [IsIntegral (D i U).left] [Smooth (D i U).hom]

local instance chartComparisonAffineDifferentials : Module.Free (A i U) Ω[(A i U)⁄ℂ] :=
  Module.Free.of_basis U.c.frame
local instance chartComparisonAffineOverIntegral : IsIntegral (affineOver (A i U)).left :=
  inferInstanceAs (IsIntegral (Z i U).left)
local instance chartComparisonAffineOverSmooth : Smooth (affineOver (A i U)).hom :=
  inferInstanceAs (Smooth (Z i U).hom)

private abbrev ρ := principalAnalyticCartierResidue i hI hT hD hE hB hA
private abbrev r := principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U
private abbrev AL (q : ℕ) := affineCartierLogModule (A i U) q U.c.g U.c.normalRegular

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]
  (S : Opens (schemeComplexPoints (Z i U))) (T : Opens (N × ℂ))
  (e : Diffeomorph 𝓘(ℂ,E (Z i U)) 𝓘(ℂ,N × ℂ) S T ∞)
  (d : Diffeomorph 𝓘(ℂ,E (D i U)) 𝓘(ℂ,N) (preimageOpen (k i U) S) (normalZeroOpen T) ∞)
  (hN : ∀ z : preimageOpen (k i U) S, (e ⟨schemeComplexPoints.map (k i U) z.val,z.property⟩).val = ((d z).val,0))
  (hG : ∀ z : S, (e z).val.2 = RegularFunctions.globalEvaluation z.val (affineTopEquation (A i U) U.c.g))

private abbrev V (B : Opens (schemeComplexPoints (Z i U))) := (openImageFunctor (f i U)).obj B
private abbrev W (B : Opens (schemeComplexPoints (Z i U))) := openDiffeomorphImage d (preimageOpen (k i U) B)
private abbrev R (B : Opens (schemeComplexPoints (Z i U))) := openDiffeomorphImage e B
private abbrev eY (B : Opens (schemeComplexPoints (Z i U))) := cartesianNormalAmbientMap (f i U) S T e B
private abbrev eX (B : Opens (schemeComplexPoints (Z i U))) :=
  cartesianNormalDivisorMap (k i U) (w i U) (f i U) (j i) (h i U) S T d B
private abbrev hY (B : Opens (schemeComplexPoints (Z i U))) := cartesianNormalAmbientMap_smooth (f i U) S T e B
private abbrev hX (B : Opens (schemeComplexPoints (Z i U))) :=
  cartesianNormalDivisorMap_smooth (k i U) (w i U) (f i U) (j i) (h i U) S T d B

private theorem chartOpenImage_le (B : Opens (schemeComplexPoints (Z i U))) :
    V i U B ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1 := by
  rintro x ⟨y,_,rfl⟩
  have h₀ := (mem_analyticOpenRange_iff (f i U) (schemeComplexPoints.map (f i U) y)).mp ⟨y,rfl⟩
  change (schemeComplexPoints.map (f i U) y).underlying ∈ U.U.1
  change (schemeComplexPoints.map (f i U) y).underlying ∈ Set.range U.U.2.fromSpec at h₀
  rwa [U.U.2.range_fromSpec] at h₀

include hG in
private theorem chartEvaluation_normal (B : Opens (schemeComplexPoints (Z i U)))
    (hV : V i U B ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)
    (z : R i U S T e B) :
    analyticChartOpenEvaluation Y U.U.1 (V i U B) hV (R i U S T e B)
      (eY i U S T e B) (hY i U S T e B) U.c.g z = z.val.2 := by
  let P := openDiffeomorphInverse e B z
  let z₀ := Opens.inclusion (openDiffeomorphImage_le e B) z
  let x := e.symm z₀
  let hx := hV ((eY i U S T e B z).property)
  have hFrom := sectionEvaluationOn_fromSpec Y U.U.2 P.val hx U.c.g
  have he := congrArg (fun a : T => a.val.2) (e.apply_symm_apply z₀)
  exact hFrom.trans ((hG x).symm.trans he)

private def unitNumerator (q : ℕ) (B : Opens (schemeComplexPoints (Z i U)))
    (t : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :=
  analyticUnitSectionOn (Z i U) B (affineLogNumeratorSection (A i U) (q+1) U.c.g U.c.normalRegular t)

include ht hN hG in
theorem principalAnalyticCartierResidueOnChart_unit_point
    (B : Opens (schemeComplexPoints (Z i U)))
    (hV : V i U B ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)
    (q : ℕ) (y : preimageOpen (k i U) S) (hy : y.val ∈ preimageOpen (k i U) B)
    (v : Fin q → N) (t : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :
    analyticResidueNumeratorPoint (A i U) U.c.g U.c.normalRegular (k i U) q S T e y v B hy (unitNumerator i U q B t) =
    analyticResidueSectionTargetPoint (A i U) U.c.g U.c.normalRegular (k i U) q (r i hI hT hD hE hB hA U q)
      S T d y v B hy (unitNumerator i U q B t) := by
  let a := analyticUnitOnZariskiOpen Y U.U.1 (V i U B) hV (U.principalChart.sections hI (q+1) t)
  let β := ρ i hI hT hD hE hB hA q
  let z := openDiffeomorphReadoutPoint d (preimageOpen (k i U) B) y hy
  let z' := openDiffeomorphReadoutPoint e B ⟨schemeComplexPoints.map (k i U) y.val,y.property⟩ hy
  let h₀ := normalSubset_horizontal (k i U) S T e d hN B
  let J := cartesianNormalHorizontalMap (k i U) S T e d hN B
  let Dq := SheafSections.holomorphicSheafSectionIso (E (X i)) (schemeComplexPoints (X i))
    (preimageOpen (j i) (V i U B)) q
  let Aq := SheafSections.holomorphicSheafSectionIso (E Y) (schemeComplexPoints Y) (V i U B) (q+1)
  let n : Fin (q+1) → N × ℂ := Fin.cons (0,1) (fun k => (v k,0))
  have hr := principalAnalyticCartierResidueOnChart_unit i hI hT hD hE hB hA U q B hV t
  have ha := affineAnalyticCartierNumerator_unit_readout (A i U) B (q+1) U.c.g U.c.normalRegular t
  have ha' := holomorphicPullback_fromSpecUnit U.U.2 B hV (q+1) t.val
  let γ := closedOrdinaryUnitReadout (X := Y) (q+1) U.U.1 (V i U B) hV (nativeExteriorSection Y (q+1) U.U.1 t.val)
  have hγ : Aq.inv γ =
      (Analytification.Term.analytifiedExteriorHolomorphicIso Y (q+1)).hom.val.app (op (V i U B))
        (analyticUnitOnZariskiOpen Y U.U.1 (V i U B) hV (nativeExteriorSection Y (q+1) U.U.1 t.val)) :=
    ConcreteCategory.congr_hom Aq.hom_inv_id _
  have hNum := cartesianNormalAmbientPullback (f i U) S T e B (q+1) (Aq.inv γ)
  have hRes := cartesianNormalDivisorPullback (k i U) (w i U) (f i U) (j i) (h i U) S T d B q
    (β.val.app (op (V i U B)) a)
  have hComm := cartesianNormalCoordinateMaps_comm (k i U) (w i U) (f i U) (j i) (h i U) S T e d hN B
  have hCoord := chartEvaluation_normal i U S T e hG B hV
  have hRead := analyticPrincipalResidueCoordinateReadout i hI hT hD hE hB hA U ht (V i U B) hV
    (R i U S T e B) (W i U S T d B) h₀ (eY i U S T e B) (eX i U S T d B)
    (hY i U S T e B) (hX i U S T d B) hComm hCoord q z v t
  have hF := principalAnalyticCartierResidue_forget i hI hT hD hE hB hA q
  have hForgot := congrArg (fun a₀ => a₀.hom.app (op (V i U B)) a) hF
  have hd : (Dq.inv ((Dq.hom) (β.val.app (op (V i U B)) a))) = β.val.app (op (V i U B)) a :=
    ConcreteCategory.congr_hom Dq.hom_inv_id _
  have hRes' : Dq.inv _ = β.val.app (op (V i U B)) a :=
    (congrArg Dq.inv hForgot.symm).trans hd
  have hp := cartesianNormalReadoutPoint (k i U) S T e d hN B y hy
  let num := fun p : R i U S T e B => holomorphicFormPointEvaluation (q+1) p
    (fun k => (OpenEquivalence.openTangentEquiv p).symm (n k))
  let res := holomorphicFormPointEvaluation q z (fun k => (OpenEquivalence.openTangentEquiv z).symm (v k))
  change num z' (HolomorphicPullback.pullback (openDiffeomorphInverse e B)
    (openDiffeomorphInverse_smooth e B) (q+1) _) =
    res (HolomorphicPullback.pullback (openDiffeomorphInverse d (preimageOpen (k i U) B))
      (openDiffeomorphInverse_smooth d (preimageOpen (k i U) B)) q _)
  erw [ha, ← ha', ← hγ, hNum, hr, hRes]
  exact (congrArg (fun p => num p _) hp).trans ((hRead.symm).trans
    (congrArg (fun a => res (HolomorphicPullback.pullback (eX i U S T d B) (hX i U S T d B) q a)) hRes'))

#print axioms principalAnalyticCartierResidueOnChart_unit_point

include ht hN hG in
theorem principalAnalyticCartierResidueOnChart_normal (q : ℕ)
    (a : ((L (Z i U)).obj (AL i U (q+1))).val.obj (op S)) :
    HolomorphicPullback.pullback d.symm d.symm.contMDiff q
      (r i hI hT hD hE hB hA U q S a) =
    nativeHolomorphicNormalResidue T q
      (HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1)
        ((affineAnalyticCartierNumerator (A i U) U.c.g (q+1) U.c.normalRegular).val.app (op S) a)) := by
  apply analyticResidueSectionReadout_normal (A i U) U.c.g U.c.normalRegular (k i U) q
    (r i hI hT hD hE hB hA U q) S T e d hN a
  intro y v
  apply analyticResidueSectionPoint_eq_of_units (A i U) U.c.g U.c.normalRegular U.c.frame
    U.c.normalIndex U.c.normalDerivative (k i U) q (r i hI hT hD hE hB hA U q) S T e d y v
  · exact principalAnalyticCartierResidueOnChart_restrict i hI hT hD hE hB hA U q
  · exact principalAnalyticCartierResidueOnChart_scalar i hI hT hD hE hB hA U q
  · intro B _ hy u
    obtain ⟨t,rfl⟩ := affineLogNumeratorSection_bijective (A i U) (q+1) U.c.g U.c.normalRegular |>.2 u
    exact principalAnalyticCartierResidueOnChart_unit_point i hI hT hD hE hB hA U ht S T e d hN hG
      B (chartOpenImage_le i U B) q y hy v t

#print axioms principalAnalyticCartierResidueOnChart_normal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
