import MumfordUpstream.ComplexSingularSupportDerived
import MumfordUpstream.AdditiveHolomorphicConstantCochain
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.SingularInjective

/-! The smooth singular resolution and the ordinary singular resolution
extend the same additive constant augmentation into the injective
complex used for localization. -/

namespace MumfordUpstream.AdditiveSmoothSingularResolution

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev G (X : TopCat.{0}) := sheafForget X
local instance (X : TopCat.{0}) : PreservesFiniteColimits (G X) :=
  complexSheafUnderlying_preservesFiniteColimits X
private abbrev F (X : TopCat.{0}) := (G X).mapHomologicalComplex (.up ℕ)
private abbrev c (X : TopCat.{0}) := complexSupportConstant X
private abbrev Z (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (c X)
private abbrev I (X : TopCat.{0}) := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)

variable (E : Type) (X : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

private abbrev K := (F X).obj (SmoothSheafResolution.manifoldSmoothSheafComplex E X C)
private abbrev H := (F X).obj (Holomorphic.SheafComplex.sheafComplex E X)

private def smoothData : ResolutionExactImage.Data (c X) :=
  ResolutionExactImage.changeSource
    (ResolutionExactImage.exactImage (Smooth.SingularInjective.Integration.smoothSingularResolutionData E X)
      (G X)) (complexSingularConstantIso X)

private abbrev fromConst :=
  (CochainComplex.single₀ (A X)).map (complexSingularConstantIso X).hom ≫
    (singleMapHomologicalComplex (G X) (.up ℕ) 0).inv.app (locallyConstantSheaf X)

private abbrev fromModuleConst := (CochainComplex.single₀ _).map
  (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom

private theorem standardConstant_toLocallyConstant :
    (additiveHolomorphicConstantCochainIso X).hom ≫ (F X).map (fromModuleConst X) =
      fromConst X := by
  let e := DeRhamResolution.constantComplexLocallyConstantIsoOn X
  let t := singleMapHomologicalComplex (G X) (.up ℕ) 0
  let R := CochainComplex.single₀ (A X)
  let v := (additiveStandardComplexConstantIso X).hom
  have he : v ≫ (G X).map e.hom = (complexSingularConstantIso X).hom := by
    change (complexSingularConstantIso X).hom ≫ ((G X).mapIso e).inv ≫ ((G X).mapIso e).hom = _
    simp
  have h : t.inv.app (DeRhamResolution.constantComplexSheafOn X) ≫
      (F X).map ((CochainComplex.single₀ _).map e.hom) =
      R.map ((G X).map e.hom) ≫ t.inv.app (locallyConstantSheaf X) :=
    (t.inv.naturality e.hom).symm
  change (R.map v ≫ t.inv.app _) ≫ (F X).map ((CochainComplex.single₀ _).map e.hom) = _
  rw [Category.assoc, h, ← Category.assoc, ← R.map_comp, he]

private theorem smoothStandardAugmentation_factor :
    DeRhamResolution.manifoldDeRhamSheafAugmentation E X =
      fromModuleConst X ≫ DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation E X := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    simp only [DeRhamResolution.manifoldDeRhamSheafAugmentation,
      DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation,
      DeRhamResolution.manifoldConstantToDeRham,fromModuleConst,
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,comp_f,CochainComplex.single₀_map_f_zero]
  | succ n =>
    exact (isZero_single_obj_X (.up ℕ) 0 (DeRhamResolution.constantComplexSheafOn X) (n+1)
      (Nat.succ_ne_zero n)).eq_of_src _ _

private theorem smoothData_augmentation :
    ResolutionExactImage.cochainAugmentation (smoothData E X) =
      fromConst X ≫ (F X).map (SmoothSheafResolution.manifoldSmoothSheafResolutionMap E X) := by
  apply (CochainComplex.fromSingle₀Equiv (K E X) (c X)).injective
  apply Subtype.ext
  have h := congrArg (fun v => v.f 0)
    (Smooth.SingularInjective.Integration.smoothSingularResolutionData_augmentation E X)
  change _ = _ at h
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe,comp_f,
    CochainComplex.single₀_map_f_zero,singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv,Category.id_comp,
    Functor.mapHomologicalComplex_map_f]
  have h' : (Smooth.SingularInjective.Integration.smoothSingularResolutionData E X).augmentation =
      (SmoothSheafResolution.manifoldSmoothSheafResolutionMap E X).f 0 := by
    simpa only [ResolutionExactImage.cochainAugmentation,CochainComplex.fromSingle₀Equiv_symm_apply_f_zero] using h
  exact congrArg (fun u => (complexSingularConstantIso X).hom ≫ (G X).map u) h'

def smoothToAdditiveInjective : K E X ⟶ (I X).cocomplex :=
  ResolutionExactImage.toInjective (smoothData E X) (I X)

/-- Holomorphic realization into the same ordinary injective resolution
that computes the complement of the localization triangle. -/
def holomorphicToAdditiveInjective : H E X ⟶ (I X).cocomplex :=
  (F X).map (Holomorphic.SheafComplex.inclusionSheafMap E X ≫ IntegrationSheafMap.integrationSheafMap E X) ≫
    smoothToAdditiveInjective E X

/-- The continuous comparison factors through actual restriction to
smooth singular simplices. -/
def singularToAdditiveInjectiveFromSmooth : complexSingularAbsoluteNatComplex X ⟶ (I X).cocomplex :=
  (F X).map (SmoothSheafResolution.manifoldSmoothSheafRestriction E X C) ≫ smoothToAdditiveInjective E X

theorem singularToAdditiveInjectiveFromSmooth_augmentation :
    complexSingularAugmentationNat X ≫ singularToAdditiveInjectiveFromSmooth E X = (I X).ι := by
  have h := ResolutionExactImage.toInjective_normalization (smoothData E X) (I X)
  rw [smoothData_augmentation] at h
  change (fromConst X ≫ (F X).map (SheafResolution.singularSheafResolutionMap X)) ≫
    ((F X).map (SmoothSheafResolution.manifoldSmoothSheafRestriction E X C) ≫ smoothToAdditiveInjective E X) = _
  simp only [Category.assoc] at h ⊢
  rw [← Functor.map_comp_assoc]
  exact h

theorem holomorphicToAdditiveInjective_augmentation :
    additiveHolomorphicConstantAugmentation (E := E) (M := X) ≫
      holomorphicToAdditiveInjective E X = (I X).ι := by
  have h := ResolutionExactImage.toInjective_normalization (smoothData E X) (I X)
  rw [smoothData_augmentation] at h
  let i := Holomorphic.SheafComplex.inclusionSheafMap E X
  let t := IntegrationSheafMap.integrationSheafMap E X
  let s := SmoothSheafResolution.manifoldSmoothSheafResolutionMap E X
  let v := holomorphicConstantAugmentation E X
  have h₀ : v ≫ (i ≫ t) = fromModuleConst X ≫ s := by
    rw [← Category.assoc]
    rw [show v ≫ i = DeRhamResolution.manifoldDeRhamSheafAugmentation E X from
      holomorphicConstantAugmentation_inclusion E X,
      smoothStandardAugmentation_factor,Category.assoc]
    exact congrArg (fromModuleConst X ≫ ·) (IntegrationSheafMap.integrationSheafMap_augmentation E X)
  rw [additiveHolomorphicConstantAugmentation_factor]
  change ((additiveHolomorphicConstantCochainIso X).hom ≫ (F X).map v) ≫
    ((F X).map (i ≫ t) ≫ smoothToAdditiveInjective E X) = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc,h₀,(F X).map_comp,Category.assoc,
    ← Category.assoc (additiveHolomorphicConstantCochainIso X).hom,standardConstant_toLocallyConstant]
  exact h

#print axioms singularToAdditiveInjectiveFromSmooth_augmentation
#print axioms holomorphicToAdditiveInjective_augmentation

end
end MumfordUpstream.AdditiveSmoothSingularResolution
