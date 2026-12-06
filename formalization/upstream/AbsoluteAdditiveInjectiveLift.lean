import MumfordUpstream.LocallyConstantCoefficientAugmentation
import MumfordUpstream.AbsoluteRationalAugmentationNormalization
import OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective

/-! The absolute injective lifts preserve the literal additive
augmentations used for the ordinary Betti coefficient inclusion. -/

namespace MumfordUpstream.AbsoluteAdditiveInjectiveLift

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream MumfordUpstream.RationalSingularAugmentationPullback
open MumfordUpstream.AbsoluteRationalAugmentationNormalization
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf Ab
private abbrev E := ComplexShape.embeddingUpNat
private abbrev W := ComplexShape.up ℕ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev extended {X : TopCat.{0}} (K : CochainComplex (S X) ℕ) : CochainComplex.Plus (S X) :=
  ⟨K.extend E, ⟨0,inferInstance⟩⟩

private abbrev forgetNat {X : TopCat.{0}} {V : Type*} [Category V] [Abelian V] (F : V ⥤ S X) [F.Additive] :=
  F.mapHomologicalComplex W

def absoluteAdditiveLift {X : TopCat.{0}} {V : Type*} [Category V] [Abelian V]
    (F : V ⥤ S X) [F.Additive] {K L : CochainComplex V ℕ} (f : K ⟶ L) :
    extended ((forgetNat F).obj K) ⟶ extended ((forgetNat F).obj L) :=
  ⟨extendMap ((forgetNat F).map f) E⟩

def absoluteAdditiveLiftAugmentation {X : TopCat.{0}} {V : Type*} [Category V] [Abelian V]
    (F : V ⥤ S X) [F.Additive] {B : V} {K : CochainComplex V ℕ}
    (a : (CochainComplex.single₀ V).obj B ⟶ K) :
    extended ((CochainComplex.single₀ (S X)).obj (F.obj B)) ⟶ extended ((forgetNat F).obj K) :=
  ⟨extendMap ((singleMapHomologicalComplex F W 0).inv.app B ≫ (forgetNat F).map a) E⟩

theorem absoluteAdditiveLift_augmentation {X : TopCat.{0}} {V : Type*} [Category V] [Abelian V]
    (F : V ⥤ S X) [F.Additive] {B : V} {K L : CochainComplex V ℕ}
    (a : (CochainComplex.single₀ V).obj B ⟶ K) (b : (CochainComplex.single₀ V).obj B ⟶ L)
    (f : K ⟶ L) (h : a ≫ f = b) :
    absoluteAdditiveLiftAugmentation F a ≫ absoluteAdditiveLift F f =
      absoluteAdditiveLiftAugmentation F b := by
  apply (CochainComplex.Plus.ι (S X)).map_injective
  let u := (singleMapHomologicalComplex F W 0).inv.app B
  let g := forgetNat F
  change extendMap (u ≫ g.map a) E ≫ extendMap (g.map f) E = extendMap (u ≫ g.map b) E
  rw [← extendMap_comp,Category.assoc,← g.map_comp,h]

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]

private abbrev UQ := rationalSheafForget X
private abbrev UC := sheafForget X
private abbrev Iq (I : InjectiveResolution (constantRationalSheaf X)) := I.cocomplex
private abbrev Ic := (singularInjectiveResolution X).cocomplex

def rationalAdditiveInjectiveLift (I : InjectiveResolution (constantRationalSheaf X)) :
    absoluteAdditiveSingularComplex X ℚ ⟶ extended ((forgetNat (UQ X)).obj (Iq X I)) :=
  absoluteAdditiveLift (UQ X) (toInjective (openCochainSingularResolution X) I)

def rationalAdditiveInjectiveAugmentation (I : InjectiveResolution (constantRationalSheaf X)) :
    rationalLocallyConstantComplex X ⟶ extended ((forgetNat (UQ X)).obj (Iq X I)) :=
  absoluteAdditiveLiftAugmentation (UQ X)
    ((CochainComplex.single₀ _).map (constantModuleIso X Q).inv ≫ I.ι)

theorem rationalAdditiveInjectiveLift_augmentation (I : InjectiveResolution (constantRationalSheaf X)) :
    absoluteRationalAugmentation X ≫ rationalAdditiveInjectiveLift X I =
      rationalAdditiveInjectiveAugmentation X I :=
  absoluteAdditiveLift_augmentation (UQ X) _ _ _ (openCochainToInjective_normalization X I)

def complexAdditiveInjectiveLift :
    absoluteAdditiveSingularComplex X ℂ ⟶ extended ((forgetNat (UC X)).obj (Ic X)) :=
  absoluteAdditiveLift (UC X) (singularSheafToInjective X)

def complexAdditiveInjectiveAugmentation :
    complexLocallyConstantComplex X ⟶ extended ((forgetNat (UC X)).obj (Ic X)) :=
  absoluteAdditiveLiftAugmentation (UC X) (singularInjectiveResolution X).ι

theorem complexAdditiveInjectiveLift_augmentation :
    absoluteComplexAugmentation X ≫ complexAdditiveInjectiveLift X =
      complexAdditiveInjectiveAugmentation X :=
  absoluteAdditiveLift_augmentation (UC X) _ _ _ (singularSheafToInjective_normalization X)

#print axioms rationalAdditiveInjectiveLift_augmentation
#print axioms complexAdditiveInjectiveLift_augmentation

end
end MumfordUpstream.AbsoluteAdditiveInjectiveLift
