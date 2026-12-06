import MumfordUpstream.AnalyticPrincipalResidueChartComparison
import MumfordUpstream.AnalyticCartierLocalSignedResidue
import MumfordUpstream.AnalyticCartierDerivativeOnChart
import MumfordUpstream.AffineRegularCartierChartGeometry
import MumfordUpstream.AffineCartierComplementLift

/-! The signed analytic residue identity on an affine principal chart of
a smooth divisor in a smooth complex scheme. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.SheafStalkwiseSubcomplex
open MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

variable {Y V : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  (j : V ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i rfl
local instance principalSignedDivisorIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance principalSignedDivisorSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev c := i.ker.subschemeι
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z

variable (hI : Inv i.ker) (hT : Inv (i.ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap i))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ i.ker => U.U.1)))
  (hDis : ∀ x, c i x ∉ j.left.opensRange)
  (hRange : Set.range j.left = (Set.range (c i))ᶜ)
  (U : CartierCrossingSectionChart Y i ⊤) (ht : U.c.t = 1)

private abbrev A := Γ(Y.left,U.U.1)
private abbrev g := U.c.g
private abbrev h := U.c.normalRegular
private abbrev Z := affineComplexScheme (A i U)
private abbrev Z' := affineComplexScheme (hypersurfaceRing (g i U))
private abbrev f₀ : Z i U ⟶ Y := U.ambientOpenMap
private abbrev p : Z' i U ⟶ X i := U.closedOpenMap
private abbrev e (B : Opens (schemeComplexPoints (Z i U))) := (openImageFunctor (f₀ i U)).obj B
private abbrev r (W : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : (analyticCartierLogAdditiveTerm (c i) hI (q+1)).presheaf.obj (op W)) :=
  ((principalAnalyticCartierResidue i hI hT hD hE hB hA q).val.app (op W)) a

variable [IsDomain (A i U)] [Algebra.Smooth ℂ (A i U)]
  [IsDomain (hypersurfaceRing (g i U))] [Algebra.Smooth ℂ (hypersurfaceRing (g i U))]
  [IsIntegral (Z i U).left] [Smooth (Z i U).hom] [IsIntegral (Z' i U).left] [Smooth (Z' i U).hom]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]

local instance principalSignedAffineAmbientIntegral :
    IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (A i U)).left :=
  inferInstanceAs (IsIntegral (Z i U).left)
local instance principalSignedAffineAmbientSmooth :
    Smooth (AffineComplexPoints.affineSchemeOver ℂ (A i U)).hom :=
  inferInstanceAs (Smooth (Z i U).hom)
local instance principalSignedAffineDivisorIntegral :
    IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing (g i U))).left :=
  inferInstanceAs (IsIntegral (Z' i U).left)
local instance principalSignedAffineDivisorSmooth :
    Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing (g i U))).hom :=
  inferInstanceAs (Smooth (Z' i U).hom)
local instance principalSignedAffineOverAmbientIntegral :
    IsIntegral (affineOver (A i U)).left := inferInstanceAs (IsIntegral (Z i U).left)
local instance principalSignedAffineOverAmbientSmooth :
    Smooth (affineOver (A i U)).hom := inferInstanceAs (Smooth (Z i U).hom)
local instance principalSignedAffineOverDivisorIntegral :
    IsIntegral (affineOver (hypersurfaceRing (g i U))).left := inferInstanceAs (IsIntegral (Z' i U).left)
local instance principalSignedAffineOverDivisorSmooth :
    Smooth (affineOver (hypersurfaceRing (g i U))).hom := inferInstanceAs (Smooth (Z' i U).hom)

private abbrev j' : affinePrincipalComplementOver (A i U) (g i U) ⟶ Z i U :=
  affinePrincipalComplementInclusion (A i U) (g i U)
private abbrev k : Z' i U ⟶ Z i U := affinePrincipalDivisorMap (A i U) (g i U)
private abbrev m := analyticCartierLogOrdinaryTermMap j (c i) hI hDis
private abbrev O := analyticOpenHolomorphicCochains j

include ht hRange in
theorem principalCartierResidue_signedOnChart
    (Q : OpenPartialHomeomorph (schemeComplexPoints (Z i U)) (N × ℂ))
    (hEQ : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation (A i U) (g i U)))
    (hCQ : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map (j' i U)))
    (hQ : ContMDiffOn 𝓘(ℂ,E (Z i U)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
    (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Z i U)) ω Q.symm Q.target)
    (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (hypersurfaceRing (g i U)))
    (q : ℕ) :
    let B := principalAmbientChartOpen (A i U) Q
    let W := e i U B
    ∀ (a : (analyticCartierLogAdditiveTerm (c i) hI (q+1)).presheaf.obj (op W))
      (b : (analyticCartierLogAdditiveTerm (c i) hI (q+2)).presheaf.obj (op W)),
      (m j i hI hDis (q+2)).hom.app (op W) b =
        ((O j).d (q+1) (q+2)).hom.app (op W) ((m j i hI hDis (q+1)).hom.app (op W) a) →
      r i hI hT hD hE hB hA W (q+1) b =
        -DeRhamComplex.differential (E (X i)) (preimageOpen (f i) W) q
          (r i hI hT hD hE hB hA W q a) := by
  intro B W a b hb
  let R := A i U
  let z := g i U
  let hReg := h i U
  let : Module.Free R Ω[R⁄ℂ] := Module.Free.of_basis U.c.frame
  let : IsIntegral (affineComplexScheme R).left := inferInstanceAs (IsIntegral (Spec R))
  let : Smooth (affineComplexScheme R).hom := inferInstanceAs
    (Smooth (AffineComplexPoints.affineSchemeOver ℂ R).hom)
  let : IsIntegral (affineOver R).left := inferInstanceAs (IsIntegral (Spec R))
  let : Smooth (affineOver R).hom := inferInstanceAs
    (Smooth (AffineComplexPoints.affineSchemeOver ℂ R).hom)
  obtain ⟨hWI,hWS⟩ := affinePrincipalComplement_smoothIntegral R z hReg
  let : IsIntegral (affinePrincipalComplementOver R z).left := hWI
  let : Smooth (affinePrincipalComplementOver R z).hom := hWS
  have hEq : (c i).ker.ideal U.U = Ideal.span {z} := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact U.g_principal
  let u := affineCartierComplementLift (c i) j U.U z hEq hRange
  let H := affineCartierComplementLift_comp (c i) j U.U z hEq hRange
  let i' := affineDivisorSchemeInclusion R z
  let hI' := affineDivisorSchemeInclusion_invertible R z hReg
  let hJ' := affinePrincipalComplement_divisor_disjoint R z
  let cA := fun n => cartierPrincipalOpenSectionIso U.principalChart hI n
  let α := fun n => analyticCartierOpenChartSectionEquiv (f₀ i U) (c i) i' hI hI' n (cA n) B
  let T := principalNormalChartOpen R Q
  let e₀ := normalizedAmbientChartDiffeomorph R Q hQ hQ'
  let d := normalizedPrincipalDivisorChart R z Q hEQ hQ hQ' hDim
  let hCart := U.closedOpenMap_cartesian
  have hd := analyticCartierDerivativeOnChart j (j' i U) (f₀ i U) u H (c i) i' hI hI' hDis hJ' cA
    (cartierPrincipalOpenSectionIso_comp_regular U.principalChart hI) B (q+1) a b hb
  have hN : ∀ x : preimageOpen (k i U) B,
      (e₀ ⟨schemeComplexPoints.map (k i U) x.val,x.property⟩).val = ((d x).val,0) := by
    intro x
    exact normalizedPrincipalDivisorChart_horizontal R z Q hEQ hQ hQ' hDim x
  have hG : ∀ x : B, (e₀ x).val.2 = RegularFunctions.globalEvaluation x.val (affineTopEquation R z) := by
    intro x
    change (Q x.val).2 = RegularFunctions.globalEvaluation x.val (affineTopEquation (A i U) (g i U))
    exact hEQ x.val x.property
  have liftResidue (n : ℕ) (v : (analyticCartierLogAdditiveTerm (c i) hI (n+1)).presheaf.obj (op W)) :
      HolomorphicPullback.pullback d.symm d.symm.contMDiff n
        (analyticClosedChartFormPullback (k i U) (p i U) (f₀ i U) (f i) hCart B n
          (r i hI hT hD hE hB hA W n v)) =
      nativeHolomorphicNormalResidue T n (affineNativeNormalNumerator R z Q hQ hQ' (n+1) hReg (α (n+1) v)) := by
    have hRead := principalAnalyticCartierResidueOnChart_apply i hI hT hD hE hB hA U n B v
    have hNorm := principalAnalyticCartierResidueOnChart_normal i hI hT hD hE hB hA U ht
      B T e₀ d hN hG n (α (n+1) v)
    let pull := HolomorphicPullback.pullback d.symm d.symm.contMDiff n
    exact (congrArg pull hRead.symm).trans (show _ =
      nativeHolomorphicNormalResidue T n (affineNativeNormalNumerator R z Q hQ hQ' (n+1) hReg (α (n+1) v)) from hNorm)
  exact analyticCartierLocalSignedResidue R z hReg (j' i U) (p i U) (f₀ i U) (f i) hCart
    Q hEQ hQ hQ' hCQ hDim U.c.frame U.c.normalIndex U.c.normalDerivative hJ' q
    (α (q+1) a) (α (q+2) b) (r i hI hT hD hE hB hA W q a) (r i hI hT hD hE hB hA W (q+1) b)
    hd (liftResidue q a) (liftResidue (q+1) b)

#print axioms principalCartierResidue_signedOnChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
