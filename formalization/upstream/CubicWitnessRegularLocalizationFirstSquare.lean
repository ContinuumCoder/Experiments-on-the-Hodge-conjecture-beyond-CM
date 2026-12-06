import MumfordUpstream.AdditiveDerivedConstantHomeomorphism
import MumfordUpstream.AnalyticCartierConstantRestriction
import MumfordUpstream.CubicWitnessRegularAnalyticLog
import MumfordUpstream.CubicWitnessRegularComplementHomeomorphism
import MumfordUpstream.ComplexDerivedConstantHomeomorphismScalar
import MumfordUpstream.AdditiveHolomorphicConstantScalar
import MumfordUpstream.AnalyticCartierStandardScalar
import MumfordUpstream.AnalyticCartierLogScalar

/-! The actual logarithmic realization on the original cubic witness
extends ordinary restriction from constant coefficients. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev W := CubicAlgebraicAmbient.witnessOriginalComplementOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := i.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hD := witnessRegularCartier_disjoint
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev S := schemeComplexPointsFunctor.obj W
private abbrev U := witnessRegularLocalizationOpen
private abbrev A (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}

open CubicAlgebraicAmbient in
local instance firstSquareAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance firstSquareNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance firstSquareIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance firstSquareDerived (Z : TopCat.{0}) : HasDerivedCategory (A Z) := HasDerivedCategory.standard _
local instance firstSquareMono :
    ∀ n, Mono (analyticCartierLogOrdinaryTermMap j c hI hD n) := witnessRegularAnalyticLogOrdinary_mono

private abbrev J := schemeComplexPointsFunctor.map j
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)
private abbrev Yₕ := analyticOrdinaryHolomorphicCochains Y
private abbrev a := additiveHolomorphicConstantAugmentation
  (E := RegularSmoothness.NativeModel Y) (M := schemeComplexPoints Y)
private abbrev inc := analyticCartierOrdinaryInclusion j c hI hD witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev b := analyticLogToStandardComplement j c hI hD witnessRegularAnalyticLogDifferential
private abbrev e : S ≅ (Opens.toTopCat T).obj U := TopCat.isoOfHomeo witnessRegularComplementPointHomeomorphism

theorem witnessRegularComplement_topologicalInclusion : J = e.hom ≫ U.inclusion' := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact (witnessRegularComplementPointHomeomorphism_apply x).symm

private abbrev d := derivedRestrictionThroughHomeomorphism U e J witnessRegularComplement_topologicalInclusion

/-- Realize the genuine log complex in the object of the ordinary
localization triangle defined by its underlying topological open. -/
def witnessRegularLogLocalizationMap :
    (Q T).obj (positiveComplex L) ⟶ witnessRegularLocalizationTriangle.obj₂ :=
  b ≫ d.hom

theorem witnessRegularLogLocalizationMap_factor : witnessRegularLogLocalizationMap = b ≫ d.hom := rfl

theorem witnessRegularLogLocalizationMap_nonzero_of_standard (n : ℤ)
    (h : (DerivedCategory.Plus.homologyFunctor (A T) n).map b ≠ 0) :
    (DerivedCategory.Plus.homologyFunctor (A T) n).map witnessRegularLogLocalizationMap ≠ 0 := by
  let H := DerivedCategory.Plus.homologyFunctor (A T) n
  intro hn
  change H.map (b ≫ d.hom) = 0 at hn
  rw [H.map_comp] at hn
  apply h
  apply (cancel_mono (H.map d.hom)).mp
  rw [zero_comp]
  exact hn

private theorem augmentation_isIso : IsIso ((Q T).map (positiveComplexMap a)) := by
  let m := positiveComplexMap a
  let h := additiveHolomorphicConstantAugmentation_quasiIso
    (E := RegularSmoothness.NativeModel Y) (M := schemeComplexPoints Y)
  exact Localization.inverts (Q T) (CochainComplex.Plus.quasiIso (A T)) m
    ((HomologicalComplex.quasiIso_extendMap_iff a (ComplexShape.embeddingUpIntGE 0)).mpr h)

/-- The left vertical isomorphism for comparison with the ordinary
localization triangle.  Its underlying degree zero is the constant form. -/
def witnessRegularHolomorphicConstantIso :
    (Q T).obj (positiveComplex Yₕ) ≅ witnessRegularLocalizationTriangle.obj₁ :=
  (@asIso _ _ _ _ ((Q T).map (positiveComplexMap a)) augmentation_isIso).symm ≪≫ constantEmbeddingChange T

theorem witnessRegularLogLocalization_firstSquare :
    (Q T).map (positiveComplexMap inc) ≫ witnessRegularLogLocalizationMap =
      witnessRegularHolomorphicConstantIso.hom ≫ witnessRegularLocalizationTriangle.mor₁ := by
  let α := @asIso _ _ _ _ ((Q T).map (positiveComplexMap a)) augmentation_isIso
  let k := (Q T).map (positiveComplexMap inc)
  let γ := (constantEmbeddingChange T).hom
  let m := additiveDerivedConstantRestriction T U
  have h₁ : α.hom ≫ k ≫ b = derivedComplexConstantRestriction J := by
    have h := analyticLogToStandardComplement_constants j c hI hD witnessRegularAnalyticLogDifferential
    have hm : positiveComplexMap (a ≫ inc) = positiveComplexMap a ≫ positiveComplexMap inc := by
      apply (CochainComplex.Plus.ι (A T)).map_injective
      exact HomologicalComplex.extendMap_comp _ _ _
    rw [hm,Functor.map_comp,Category.assoc] at h
    exact h
  have h₂ : derivedComplexConstantRestriction J ≫ d.hom = γ ≫ m :=
    derivedRestrictionThroughHomeomorphism_constants U e J witnessRegularComplement_topologicalInclusion
  apply (cancel_epi α.hom).mp
  change α.hom ≫ k ≫ (b ≫ d.hom) = α.hom ≫ (α.inv ≫ γ) ≫ m
  rw [← Category.assoc k b d.hom,← Category.assoc α.hom,h₁,Category.assoc,
    α.hom_inv_id_assoc,h₂]

#print axioms witnessRegularLogLocalization_firstSquare

private abbrev P {V W : TopCat.{0}} (f : V ⟶ W) := complexSupportPushforward f
local instance firstSquarePushforwardScalar {V W : TopCat.{0}} (f : V ⟶ W) : (P f).Additive :=
  complexSupportPushforward_additive f
private abbrev R {V W : TopCat.{0}} (f : V ⟶ W) := (P f).rightDerivedFunctorPlus

/-- Complex multiplication on the ordinary open term of the witness
localization triangle. -/
def witnessRegularLocalizationOpenScalar (s : ℂ) :
    witnessRegularLocalizationTriangle.obj₂ ⟶ witnessRegularLocalizationTriangle.obj₂ :=
  (R U.inclusion').map (complexAdditiveConstantDerivedScalar ((Opens.toTopCat T).obj U) s)

/-- Transport scalar compatibility from the scheme complement to the
topological open used in the ordinary localization triangle. -/
theorem witnessRegularLogLocalizationMap_scalar_of_standard (s : ℂ)
    (φ : (Q T).obj (positiveComplex L) ⟶ (Q T).obj (positiveComplex L))
    (hφ : φ ≫ b = b ≫ (R J).map (complexStandardConstantDerivedScalar S s)) :
    φ ≫ witnessRegularLogLocalizationMap = witnessRegularLogLocalizationMap ≫ witnessRegularLocalizationOpenScalar s := by
  let q := witnessRegularLocalizationOpenScalar s
  have hd : (R J).map (complexStandardConstantDerivedScalar S s) ≫ d.hom = d.hom ≫ q :=
    derivedRestrictionThroughHomeomorphism_scalar U e J witnessRegularComplement_topologicalInclusion s
  change φ ≫ (b ≫ d.hom) = (b ≫ d.hom) ≫ q
  rw [← Category.assoc φ,hφ,Category.assoc,hd,Category.assoc]

#print axioms witnessRegularLogLocalizationMap_scalar_of_standard

/-- The constant comparison on the ordinary term preserves the scalar
on the same additive localization triangle. -/
theorem witnessRegularHolomorphicConstantIso_scalar (s : ℂ) :
    (Q T).map (positiveComplexMap (additiveHolomorphicCochainScalar
      (E := RegularSmoothness.NativeModel Y) (M := schemeComplexPoints Y) s)) ≫
      witnessRegularHolomorphicConstantIso.hom =
    witnessRegularHolomorphicConstantIso.hom ≫ complexAdditiveConstantDerivedScalar T s := by
  let α := @asIso _ _ _ _ ((Q T).map (positiveComplexMap a)) augmentation_isIso
  let q := Q T
  let g := constantEmbeddingChange T
  let v := complexStandardConstantDerivedScalar T s
  let w := complexAdditiveConstantDerivedScalar T s
  let k := additiveHolomorphicCochainScalar (E := RegularSmoothness.NativeModel Y) (M := schemeComplexPoints Y) s
  let u := q.map (positiveComplexMap k)
  have hPlus {K L M : CochainComplex (A T) ℕ} (f : K ⟶ L) (g : L ⟶ M) :
      positiveComplexMap (f ≫ g) = positiveComplexMap f ≫ positiveComplexMap g := by
    apply (CochainComplex.Plus.ι (A T)).map_injective
    exact HomologicalComplex.extendMap_comp f g _
  have h₁ : v ≫ α.hom = α.hom ≫ u := by
    change q.map (positiveComplexMap (complexStandardConstantScalar T s)) ≫ q.map (positiveComplexMap a) =
      q.map (positiveComplexMap a) ≫ q.map (positiveComplexMap k)
    rw [← q.map_comp,← q.map_comp,← hPlus,← hPlus]
    exact congrArg (fun f => q.map (positiveComplexMap f))
      (additiveHolomorphicConstantAugmentation_scalar (E := RegularSmoothness.NativeModel Y)
        (M := schemeComplexPoints Y) s)
  have h₂ : v ≫ g.hom = g.hom ≫ w := constantEmbeddingChange_scalar T s
  have h₃ : u ≫ α.inv = α.inv ≫ v := by
    apply (cancel_epi α.hom).mp
    rw [← Category.assoc,← h₁,Category.assoc,α.hom_inv_id]
    exact (Category.comp_id v).trans (α.hom_inv_id_assoc v).symm
  change u ≫ (α.inv ≫ g.hom) = (α.inv ≫ g.hom) ≫ w
  rw [← Category.assoc u,h₃,Category.assoc,h₂,Category.assoc]

#print axioms witnessRegularHolomorphicConstantIso_scalar

/-- Scalar multiplication on the actual positive analytic logarithmic
complex of the regular witness. -/
def witnessRegularAnalyticLogDerivedScalar (s : ℂ) :
    (Q T).obj (positiveComplex L) ⟶ (Q T).obj (positiveComplex L) :=
  (Q T).map (positiveComplexMap (analyticCartierLogScalar j c hI hD witnessRegularAnalyticLogDifferential s))

theorem witnessRegularLogLocalizationMap_scalar (s : ℂ) :
    witnessRegularAnalyticLogDerivedScalar s ≫ witnessRegularLogLocalizationMap =
      witnessRegularLogLocalizationMap ≫ witnessRegularLocalizationOpenScalar s :=
  witnessRegularLogLocalizationMap_scalar_of_standard s (witnessRegularAnalyticLogDerivedScalar s)
    (analyticLogToStandardComplement_scalar_of_inclusion j c hI hD witnessRegularAnalyticLogDifferential s
      (analyticCartierLogScalar j c hI hD witnessRegularAnalyticLogDifferential s)
      (analyticCartierLogScalar_inclusion j c hI hD witnessRegularAnalyticLogDifferential s))

#print axioms witnessRegularLogLocalizationMap_scalar

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
