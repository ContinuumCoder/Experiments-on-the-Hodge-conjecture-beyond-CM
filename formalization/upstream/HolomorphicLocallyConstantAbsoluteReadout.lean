import MumfordUpstream.ClosedHolomorphicResidueConstant
import MumfordUpstream.AbsoluteComplexBettiNormalization

/-! The degree-zero locally constant realization of the holomorphic
cochain complex reads out the same ordinary Betti class. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.AbsoluteComplexBettiNormalization
open MumfordUpstream.AbsoluteFromNativeStandardTarget
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev A (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) Ab
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev LC (T : TopCat.{0}) := (sheafForget T).obj (locallyConstantSheaf T)

local instance holoLCReadoutGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance holoLCReadoutSheafDerived (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance holoLCReadoutSections (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) Ab).right_adjoint_additive

private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)
private abbrev H (T : TopCat.{0}) (n : ℕ) := (Γ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
private abbrev S (T : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A T) 0

variable (D : Over complexBase) [IsIntegral D.left] [Smooth D.hom]
private abbrev T := schemeComplexPointsFunctor.obj D
private abbrev E := RegularSmoothness.NativeModel D
local instance holoLCReadoutCharted : ChartedSpace (E D) (T D) :=
  inferInstanceAs (ChartedSpace (E D) (schemeComplexPoints D))
local instance holoLCReadoutManifold : IsManifold 𝓘(ℂ,E D) ∞ (T D) :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E D) ∞ (schemeComplexPoints D))

variable [FiniteDimensional ℝ (E D)] [MetrizableSpace (T D)]
  [StronglyLocallyContractibleSpace (T D)] [LocallyPathConnectedSpace (T D)]

private abbrev c (T : TopCat.{0}) :=
  (sheafForget T).mapIso (DeRhamResolution.constantComplexLocallyConstantIsoOn T)
private abbrev j (T : TopCat.{0}) (n : ℕ) :=
  UC.map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso T).hom) n)

theorem holomorphicLocallyConstantAbsoluteReadout (n : ℕ) :
    (H (T D) n).map (holomorphicOrdinaryToLocallyConstant D).hom ≫
      (additiveAbsoluteTargetIso (Iso.refl (LC (T D))) n).hom =
    (H (T D) n).map ((Q (T D)).map (holomorphicUnderlyingPositiveIso (T D) (E D)).inv) ≫
      (additiveHolomorphicBettiIso (T D) (E D) n).hom ≫ j (T D) n ≫ (complexBettiToLocallyConstant (T D) n).hom := by
  let Z := T D
  let h := H Z n
  let q := Q Z
  let a := additiveHolomorphicConstantAugmentation (E := E D) (M := schemeComplexPoints D)
  let u := positiveComplexMap a
  let b := holomorphicUnderlyingPositiveIso Z (E D)
  let m := h.map (q.map u)
  let β := (additiveHolomorphicBettiIso Z (E D) n).hom
  let α := (absoluteStandardAdditiveCoefficients Z).hom
  let ℓ := (S Z).map (c Z).hom
  let C₀ := (additiveAbsoluteTargetIso (Iso.refl (LC Z)) n).hom
  let C₁ := (complexAbsoluteTargetIso Z n).hom
  let N := (complexAbsoluteStandardFromNative Z n)
  have ha : IsIso (q.map u) :=
    Localization.inverts q (CochainComplex.Plus.quasiIso _) u
      ((HomologicalComplex.quasiIso_extendMap_iff a (ComplexShape.embeddingUpIntGE 0)).mpr
        (additiveHolomorphicConstantAugmentation_quasiIso (E := E D) (M := schemeComplexPoints D)))
  let : IsIso (q.map u) := ha
  have hm : Epi m := inferInstanceAs (Epi (h.map (q.map u)))
  apply (cancel_epi m).mp
  have hA : m ≫ h.map (holomorphicOrdinaryToLocallyConstant D).hom = h.map (q.map α) ≫ h.map ℓ := by
    rw [← h.map_comp,holomorphicOrdinaryToLocallyConstant_augmentation,h.map_comp]
    rfl
  have hl : h.map ℓ ≫ C₀ = C₁ := by
    let f := (c Z).hom
    have hh : f ≫ (Iso.refl (LC Z)).hom = (c Z).hom ≫ 𝟙 _ := rfl
    have he := additiveAbsoluteTargetIso_natural (c Z) (Iso.refl (LC Z)) f (𝟙 _) hh (n : ℤ)
    have hc : extendedSingleMap (𝟙 (LC Z)) = 𝟙 _ := by
      apply (CochainComplex.Plus.ι (A Z)).map_injective
      change extendMap ((CochainComplex.single₀ (A Z)).map (𝟙 (LC Z))) ComplexShape.embeddingUpNat = 𝟙 _
      rw [(CochainComplex.single₀ (A Z)).map_id,HomologicalComplex.extendMap_id]
    let G := (FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
    have hr : G.map ((Q Z).map (extendedSingleMap (𝟙 (LC Z)))) = 𝟙 _ := by
      rw [hc,(Q Z).map_id,G.map_id]
    change h.map ℓ ≫ C₀ = C₁ ≫ G.map ((Q Z).map (extendedSingleMap (𝟙 (LC Z)))) at he
    exact he.trans ((congrArg (C₁ ≫ ·) hr).trans (Category.comp_id _))
  have hβ : m ≫ h.map (q.map b.inv) ≫ β =
      h.map (q.map α) ≫ N.inv := additiveHolomorphicConstantAugmentation_Betti Z (E D) n
  have hN : N.hom ≫ C₁ = j Z n ≫ (complexBettiToLocallyConstant Z n).hom := complexAbsoluteStandard_eq Z n
  calc
    _ = (m ≫ h.map (holomorphicOrdinaryToLocallyConstant D).hom) ≫ C₀ := (Category.assoc _ _ _).symm
    _ = h.map (q.map α) ≫ C₁ := (congrArg (· ≫ C₀) hA).trans
      ((Category.assoc _ _ _).trans (congrArg (h.map (q.map α) ≫ ·) hl))
    _ = (h.map (q.map α) ≫ N.inv) ≫ j Z n ≫ (complexBettiToLocallyConstant Z n).hom := by
      rw [← hN,Category.assoc,← Category.assoc N.inv,N.inv_hom_id,Category.id_comp]
    _ = _ := by rw [← hβ]; simp only [Category.assoc]; rfl

#print axioms holomorphicLocallyConstantAbsoluteReadout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
