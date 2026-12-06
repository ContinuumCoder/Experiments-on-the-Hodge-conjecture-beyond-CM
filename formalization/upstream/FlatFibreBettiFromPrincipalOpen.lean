import MumfordUpstream.PolynomialFlatFibreBettiClass
import MumfordUpstream.CurveFlatFamilyOpenRestriction
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteOpenClass

/-! A principal equation on an open neighborhood of the whole fibre
suffices for ordinary Betti restriction of a flat fundamental class. -/

namespace MumfordUpstream.FlatFibreBettiFromPrincipalOpen

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFibrePrincipalOpen
open MumfordUpstream.PolynomialFlatFibreBettiClass
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteOpenClass.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedOpenClass.BundleCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev Line := Spec (.of ℂ[X])
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev dim {X : CS} [IsIntegral X.left] :=
  TranscendenceDimension.schemeTranscendenceDimension X.hom

theorem principal_fibre_class_from_open
    {X F : CS} [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom] [MetrizableSpace (schemeComplexPoints X)]
    [IsIntegral F.left] [IsNoetherian F.left] [Smooth F.hom] [MetrizableSpace (schemeComplexPoints F)]
    (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
    (i : F ⟶ X) [IsNoetherian (I.comap i.left).subscheme]
    {O : Scheme} (a : O ⟶ X.left) [IsOpenImmersion a]
    (v : F ⟶ Over.mk (a ≫ X.hom)) (hv : v.left ≫ a = i.left)
    (f : O ⟶ Line) [Flat f] [Flat ((I.comap a).subschemeι ≫ f)]
    (c : ℂ) (h : IsPullback v.left F.hom f (evalPoint c))
    (d p : ℕ) (hn : (d + 1) + p = dim (X := X)) (hd : d + p = dim (X := F))
    (hbound : ∀ C : irreducibleComponents (I.comap i.left).subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint F (I.comap i.left) C)) F.hom ≤ d) :
    Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) i
      (schemeGradedAbsoluteCycleClass X (d + 1) p hn (subschemeCycle X I (d + 1))) =
      schemeGradedAbsoluteCycleClass F d p hd (subschemeCycle F (I.comap i.left) d) := by
  let Y := Over.mk (a ≫ X.hom)
  let j : Y ⟶ X := Over.homMk a rfl
  let : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion a)
  have hvi : v ≫ j = i := by
    apply Over.OverMorphism.ext
    exact hv
  let : Nonempty Y.left := ⟨v.left (genericPoint F.left)⟩
  let : IsIntegral Y.left := isIntegral_of_isOpenImmersion j.left
  let : Smooth Y.hom := inferInstanceAs (Smooth (a ≫ X.hom))
  let : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian j.left
  let : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace j.left
  let : IsNoetherian Y.left := ⟨⟩
  let : IsNoetherian O := inferInstanceAs (IsNoetherian Y.left)
  let : MetrizableSpace (schemeComplexPoints Y) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.metrizableSpace
  let J := I.comap a
  let : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  let : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace J.subschemeι
  let : IsNoetherian J.subscheme := ⟨⟩
  have hI : J.comap v.left = I.comap i.left := by
    change (I.comap a).comap v.left = _
    rw [← Scheme.IdealSheafData.comap_comp, hv]
  let : IsNoetherian (J.comap v.left).subscheme := hI.symm ▸
    inferInstanceAs (IsNoetherian (I.comap i.left).subscheme)
  have hbound' : ∀ C : irreducibleComponents (J.comap v.left).subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint F (J.comap v.left) C)) F.hom ≤ d :=
    hI.symm ▸ hbound
  let he := openOverGraded_codimension j (d + 1) p hn
  have hδ : Betti.AffineDimension.Realization.functionFieldDifferentialDimension F.hom + 1 =
      Betti.AffineDimension.Realization.functionFieldDifferentialDimension Y.hom := by
    change d + p = TranscendenceDimension.schemeTranscendenceDimension F.hom at hd
    rw [← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension,
      ← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension,
      ← he, ← hd]
    omega
  have hres := principal_fibre_class (X := Y) (F := F) J f v h d p he hd hδ hbound'
  have hc : subschemeCycle F (J.comap v.left) d = subschemeCycle F (I.comap i.left) d := by
    congr 1
  rw [hc] at hres
  have hopen := LinearMap.congr_fun (schemeGradedAbsoluteCycleClass_openRestriction j (d + 1) p hn)
    (subschemeCycle X I (d + 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hopen
  have hcyc : OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction j
      (d + 1) (subschemeCycle X I (d + 1)) = subschemeCycle Y J (d + 1) :=
    subschemeCycle_openRestriction X I a (d + 1)
  rw [hcyc] at hopen
  have hMap : Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) i =
      Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) j ≫
        Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) v :=
    (congrArg (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p)) hvi).symm.trans
      ((Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) (2 * p)).map_comp j.op v.op)
  rw [hMap]
  change Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) v
    (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) j
      (schemeGradedAbsoluteCycleClass X (d + 1) p hn (subschemeCycle X I (d + 1)))) = _
  exact (congrArg (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) v) hopen.symm).trans hres

#print axioms principal_fibre_class_from_open

end
end MumfordUpstream.FlatFibreBettiFromPrincipalOpen
