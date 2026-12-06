import MumfordUpstream.AffineCartierNumeratorMultiply
import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.AnalyticAffineCartierNumeratorKernel
import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.AnalyticGlobalSmul
import MumfordUpstream.AnalyticOrdinaryComplementMap

/-! The actual analytified Cartier form on the complement is the
ordinary holomorphic numerator divided by the same chosen equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.AnalyticGlobalSmul
open MumfordUpstream.AffineNativeForms
open MumfordUpstream.AnalyticPoleComplementMap
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.SheafCohomology.AffineH.Projective
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

private abbrev Y := affineOver A
private abbrev D (g : A) := affineDivisorSchemeInclusion A g

variable [IsIntegral (Y A).left] [Smooth (Y A).hom]
  {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]

private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification (Y A)
private abbrev E (q : ℕ) := Analytification.Term.analytifiedExteriorHolomorphicIso (Y A) q

/-- On the actual complement, multiplying the Cartier form by the
equation is the native holomorphic pullback of its ordinary numerator. -/
theorem analyticAffineLogFraction_square (q : ℕ) (g : A) (hg : IsRegular g)
    (h : ∀ x, D A g x ∉ j.left.opensRange) :
    affineAnalyticCartierNumerator A g q hg ≫ holomorphicExteriorToPushforward j q =
      analyticCartierLogComplementMap j (D A g) q (affineDivisorSchemeInclusion_invertible A g hg) h ≫
        analyticGlobalSmulHom (Y A) _ (affineTopEquation A g) := by
  let I := affineDivisorSchemeInclusion_invertible A g hg
  let c := analyticCartierLogComplementMap j (D A g) q I h
  let u := regularToCartierLogModule (Y A) (D A g) q I
  let N := affineCartierLogNumeratorEmbedding A q g hg
  let r := affineTopEquation A g
  have hR : (L A).map u ≫ c = (E A q).hom ≫ holomorphicExteriorToPushforward j q := by
    exact (analyticCartierLogComplementMap_comp_regular j (D A g) q I h).trans
      ((congrArg (analyticPoleComplementMap j (exteriorModuleSheaf (Y A) q) q)
        (exteriorModuleSheafToPushforward_eq_openAdjunct j q)).trans
        (analyticPoleComplementMap_ordinary_pullback j q))
  calc
    _ = (L A).map N ≫ ((E A q).hom ≫ holomorphicExteriorToPushforward j q) := Category.assoc _ _ _
    _ = (L A).map N ≫ ((L A).map u ≫ c) := congrArg (fun k => (L A).map N ≫ k) hR.symm
    _ = (L A).map (N ≫ u) ≫ c := by rw [Functor.map_comp,Category.assoc]
    _ = (L A).map (globalSmulHom (affineCartierLogModule A q g hg) r) ≫ c :=
      congrArg (fun k => (L A).map k ≫ c) (affineCartierLogNumeratorEmbedding_comp_regular A q g hg)
    _ = analyticGlobalSmulHom (Y A) _ r ≫ c :=
      congrArg (fun k => k ≫ c) (analytification_map_globalSmulHom (Y A) (affineCartierLogModule A q g hg) r)
    _ = _ := analyticGlobalSmulHom_naturality (Y A) c r

#print axioms analyticAffineLogFraction_square

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
