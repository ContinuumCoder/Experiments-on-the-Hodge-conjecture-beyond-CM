import MumfordUpstream.CubicWitnessRegularLocalizationFirstSquare
import MumfordUpstream.CubicWitnessRegularAnalyticLogComparison
import MumfordUpstream.AnalyticCartierAbsoluteBetti
import MumfordUpstream.GlobalCochainExtendComparison

/-! The log realization and its ordinary compact-lift readout use the
same cochain on the actual original scheme complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.GlobalCochainExtendComparison
open MumfordUpstream.ComplexSupportInjective
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev T := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev X := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev Y := witnessRegularAmbientOver
private abbrev W := witnessOriginalComplementOver
private abbrev U := witnessRegularLocalizationOpen
private abbrev j := witnessOriginalComplementInRegular
private abbrev J := schemeComplexPointsFunctor.map j
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev c := i.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint
private abbrev A (T₀ : TopCat.{0}) := T₀.Sheaf Ab
private abbrev P := TopCat.Sheaf.pushforward Ab J
local instance regularOrdinaryComparisonDerived (T₀ : TopCat.{0}) : HasDerivedCategory (A T₀) :=
  HasDerivedCategory.standard _
local instance regularOrdinaryComparisonPushAdd : P.Additive := ⟨by intros; rfl⟩
local instance regularOrdinaryComparisonAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularOrdinaryComparisonNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance regularOrdinaryComparisonIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularOrdinaryComparisonMono : ∀ n, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ n) :=
  witnessRegularAnalyticLogOrdinary_mono
private abbrev Q (T₀ : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T₀)
private abbrev R := P.rightDerivedFunctorPlus
private abbrev H := RegularSmoothness.NativeModel W
private abbrev η := P.rightDerivedFunctorPlusUnit
private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev L := additiveHolomorphicPlus X H
private abbrev O := analyticOrdinaryHolomorphicCochains W
private abbrev v := witnessRegularAnalyticLogOrdinaryPlus hd
private abbrev m := analyticCartierLogCochainInclusion j c hI hJ hd

private abbrev f : positiveComplex witnessRegularAnalyticLogCochain ⟶
    P.mapCochainComplexPlus.obj (positiveComplex O) :=
  ⟨extendMap m E ≫ (mapExtendCanonicalIso P O E).inv⟩

/-- Canonical transport from the ordinary positive holomorphic complex
to the same complex built before forgetting coefficients. -/
theorem witnessRegularLogOrdinaryPlus_eq_positive :
    v = f ≫ P.mapCochainComplexPlus.map (holomorphicUnderlyingPositiveIso X H).inv := by
  apply (CochainComplex.Plus.ι (A T)).map_injective
  let F := complexSheafUnderlying X
  let : F.Additive := complexSheafUnderlying_additive X
  let L₀ := Holomorphic.SheafComplex.sheafComplex H X
  let e := Complex.Extension.mapExtendIso P E O
  let d := Complex.Extension.mapExtendIso F E L₀
  change extendMap m E ≫ e.inv ≫ (P.mapHomologicalComplex (.up ℤ)).map d.inv =
    extendMap m E ≫ (mapExtendCanonicalIso P O E).inv ≫
      (P.mapHomologicalComplex (.up ℤ)).map (mapExtendCanonicalIso F L₀ E).inv
  rw [show e = mapExtendCanonicalIso P O E from globalCochainExtendComparison P O E,
    show d = mapExtendCanonicalIso F L₀ E from globalCochainExtendComparison F L₀ E]

theorem witnessRegularLogStandardComparison_factor :
    analyticLogToStandardComplement j c hI hJ hd =
      ((Q T).map v ≫ η.app L) ≫
        R.map (((Q X).map (holomorphicUnderlyingPositiveIso X H).hom) ≫
          (ordinaryHolomorphicComplexConstantIso W).hom ≫ (Q X).map (constantCochainPlusIso W).inv) := by
  let t := holomorphicUnderlyingPositiveIso X H
  let e := (ordinaryHolomorphicComplexConstantIso W).hom ≫ (Q X).map (constantCochainPlusIso W).inv
  have he : v ≫ P.mapCochainComplexPlus.map t.hom = f := by
    rw [witnessRegularLogOrdinaryPlus_eq_positive,Category.assoc,← P.mapCochainComplexPlus.map_comp,
      t.inv_hom_id]
    exact (congrArg (f ≫ ·) (P.mapCochainComplexPlus.map_id _)).trans (Category.comp_id _)
  have hn := (η.naturality t.hom).symm
  change η.app L ≫ R.map ((Q X).map t.hom) =
    (Q T).map (P.mapCochainComplexPlus.map t.hom) ≫ η.app (positiveComplex O) at hn
  change (((Q T).map f ≫ η.app (positiveComplex O)) ≫ R.map (ordinaryHolomorphicComplexConstantIso W).hom) ≫
      R.map ((Q X).map (constantCochainPlusIso W).inv) =
    ((Q T).map v ≫ η.app L) ≫ R.map ((Q X).map t.hom ≫ e)
  simp only [Category.assoc]
  rw [← R.map_comp, R.map_comp ((Q X).map t.hom), reassoc_of% hn, ← (Q T).map_comp_assoc,he]

#print axioms witnessRegularLogOrdinaryPlus_eq_positive
#print axioms witnessRegularLogStandardComparison_factor

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
