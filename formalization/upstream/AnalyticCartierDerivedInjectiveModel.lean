import MumfordUpstream.AnalyticCartierConstantRestriction
import MumfordUpstream.AdditiveSmoothSingularResolution
import MumfordUpstream.PositiveDerivedImageHomology
import MumfordUpstream.AbsoluteInjectiveIntegerAugmentation

/-! Compute the analytic log realization through the literal additive
injective resolution of complex constants on the scheme complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AdditiveSmoothSingularResolution
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicTopology.Sheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev A (Z : Over complexBase) := (T Z).Sheaf B
private abbrev F (Z : Over complexBase) := sheafForget (T Z)
local instance (Z : Over complexBase) : HasDerivedCategory (A Z) := HasDerivedCategory.standard _
private abbrev Q (Z : Over complexBase) := DerivedCategory.Plus.Q (C := A Z)
private abbrev I (Z : Over complexBase) :=
  OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (T Z) (AddCommGrpCat.of ℂ)

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
local instance logInjectiveCharted (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    ChartedSpace (E Z) (T Z) := inferInstanceAs (ChartedSpace (E Z) (schemeComplexPoints Z))
local instance logInjectiveManifold (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    IsManifold 𝓘(ℂ,E Z) ∞ (T Z) := inferInstanceAs (IsManifold 𝓘(ℂ,E Z) ∞ (schemeComplexPoints Z))
private abbrev P := TopCat.Sheaf.pushforward B (schemeComplexPointsFunctor.map j)
local instance logInjectivePushAdditive : (P j).Additive := ⟨by intros; rfl⟩

private abbrev L₀ := analyticOrdinaryHolomorphicCochains
private abbrev t := holomorphicToAdditiveInjective (E U) (T U)
private abbrev H (Z : Over complexBase) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (A Z) n

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hdis : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x
private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI hdis

variable [∀ n, Mono (m j i hI hdis n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (L i hI n)),
    ∃ b : (stalk x).obj (L i hI (n+1)),
      (stalk x).map (m j i hI hdis (n+1)) b =
        (stalk x).map (m j i hI hdis n ≫ (analyticOpenHolomorphicCochains j).d n (n+1)) a)

/-- The actual cochain model of the map into the complement, using the
canonical injective resolution on the complement. -/
def analyticLogToComplementInjectiveCochain :=
  analyticCartierLogCochainInclusion j i hI hdis hd ≫
    ((P j).mapHomologicalComplex (.up ℕ)).map (t (U := U))

private abbrev E₀ := ComplexShape.embeddingUpIntGE 0

/-- Nonvanishing in the injective model detects the analytic log
comparison before changing the presentation of the constant sheaf. -/
theorem analyticLogToStandardComplement_homology_nonzero (n : ℕ)
    (hn : homologyMap (analyticLogToComplementInjectiveCochain j i hI hdis hd) n ≠ 0) :
    (H Y (n : ℤ)).map (analyticLogToStandardComplement j i hI hdis hd) ≠ 0 := by
  let r := (P j).rightDerivedFunctorPlus
  let g := analyticCartierLogCochainInclusion j i hI hdis hd
  let t₀ := t (U := U)
  let b := r.map (ordinaryHolomorphicComplexConstantIso U).hom
  let e := r.map ((Q U).map (constantCochainPlusIso U).inv)
  let c := positiveCochainToRightDerivedPushforward (P j) _ (L₀ U) g
  let H₀ := H Y (n : ℤ)
  let s := r.map ((Q U).map (positiveComplexMap t₀))
  have he (k : ℤ) : Injective ((positiveComplex (I U).cocomplex).obj.X k) := by
    change Injective (((I U).cocomplex.extend E₀).X k)
    have eqEmbedding : E₀ = ComplexShape.embeddingUpNat :=
      MumfordUpstream.AbsoluteInjectiveIntegerAugmentation.embeddingUpIntGE_zero_eq_nat
    rw [eqEmbedding]
    exact OAI.Algebra.Homology.LiftToInjective.CochainComplex.injective_extend_nat
      (I U).cocomplex (I U).injective k
  have ht := positiveDerivedImage_homology_nonzero (P j) he
    (analyticLogToComplementInjectiveCochain j i hI hdis hd) n hn
  have h := positiveCochainToRightDerivedPushforward_postcomp (P j) g t₀
  change c ≫ s = positiveCochainToRightDerivedPushforward (P j) _ (I U).cocomplex
    (analyticLogToComplementInjectiveCochain j i hI hdis hd) at h
  intro hz
  change H₀.map ((c ≫ b) ≫ e) = 0 at hz
  rw [H₀.map_comp,H₀.map_comp] at hz
  have h₀ : H₀.map c ≫ H₀.map b = 0 :=
    (cancel_mono (H₀.map e)).mp (by rw [zero_comp]; exact hz)
  have h₁ : H₀.map c = 0 := (cancel_mono (H₀.map b)).mp (by rw [zero_comp]; exact h₀)
  apply ht
  change H₀.map (positiveCochainToRightDerivedPushforward (P j) _ (I U).cocomplex
    (analyticLogToComplementInjectiveCochain j i hI hdis hd)) = 0
  rw [← h,H₀.map_comp,h₁,zero_comp]

#print axioms analyticLogToStandardComplement_homology_nonzero

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
