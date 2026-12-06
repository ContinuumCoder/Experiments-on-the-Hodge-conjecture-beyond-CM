import MumfordUpstream.AbsoluteAdditiveInjectiveLift
import MumfordUpstream.ExtendedCoefficientAugmentation
import MumfordUpstream.RationalResolutionDerivedGlobal
import MumfordUpstream.SingularResolutionGlobalSections
import MumfordUpstream.LocallyConstantAbsoluteTarget

/-! Both native standard constant sheaves and the literal locally constant
coefficients augment the same underlying injective resolutions. -/

namespace MumfordUpstream.AbsoluteInjectiveIntegerAugmentation

open CategoryTheory HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic
open MumfordUpstream.AbsoluteAdditiveInjectiveLift MumfordUpstream.ExtendedCoefficientAugmentation
open MumfordUpstream.IntegerResolutionAugmentation MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.SingularResolutionGlobalSections
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev e := ComplexShape.embeddingUpNat
private abbrev Z := ComplexShape.up ℤ
private abbrev W := ComplexShape.up ℕ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf Ab
private abbrev sz (A : Type*) [Category A] [Abelian A] := HomologicalComplex.single A Z 0
private abbrev sn (A : Type*) [Category A] [Abelian A] := HomologicalComplex.single A W 0

theorem embeddingUpIntGE_zero_eq_nat : ComplexShape.embeddingUpIntGE 0 = e := by
  change ComplexShape.embeddingUpIntGE 0 = ComplexShape.embeddingUpNat
  unfold ComplexShape.embeddingUpIntGE ComplexShape.embeddingUpNat ComplexShape.Embedding.mk'
  congr 1
  funext n
  exact zero_add (n : ℤ)

private theorem augmentation_change_embedding {C : Type*} [Category C] [Abelian C]
    {A B : C} {K : CochainComplex C ℕ} (u : A ⟶ B) (a : (sn C).obj B ⟶ K)
    {d d' : W.Embedding Z} (h : d = d') (z : d.f 0 = 0) (z' : d'.f 0 = 0) :
    ((sz C).map u ≫ (extendSingleIso d B 0 0 z).inv ≫ extendMap a d) ≫
        (eqToIso (congrArg (K.extend ·) h)).hom =
      (sz C).map u ≫ (extendSingleIso d' B 0 0 z').inv ≫ extendMap a d' := by
  subst d'
  simp only [eqToIso_refl,Iso.refl_hom,Category.comp_id]

private theorem intAugmentation_from_isomorphic_coefficient
    {C : Type*} [Category C] [Abelian C] {A B : C} (q : A ≅ B) (I : InjectiveResolution A) :
    intAugmentation I =
      (sz C).map q.hom ≫ (extendSingleIso e B 0 0 rfl).inv ≫ extendMap ((sn C).map q.inv ≫ I.ι) e := by
  let u := (extendSingleIso e A 0 0 rfl).inv
  let w := (extendSingleIso e B 0 0 rfl).inv
  let g := e.extendFunctor C
  have h : (sz C).map q.hom ≫ w = u ≫ g.map ((sn C).map q.hom) :=
    extend_single_inv_natural q.hom
  change u ≫ g.map I.ι = (sz C).map q.hom ≫ w ≫ g.map ((sn C).map q.inv ≫ I.ι)
  rw [← Category.assoc, h, Category.assoc, ← g.map_comp, ← (sn C).map_comp_assoc,
    q.hom_inv_id, (sn C).map_id, Category.id_comp]

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]

private abbrev UQ := rationalSheafForget X
private abbrev UC := sheafForget X
private abbrev q := constantModuleIso X Q
private abbrev c := OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn X

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] in
theorem rationalAdditiveInjectiveAugmentation_integer (I : InjectiveResolution (constantRationalSheaf X)) :
    (singleMapHomologicalComplex (UQ X) Z 0).inv.app (constantRationalSheaf X) ≫
        ((UQ X).mapHomologicalComplex Z).map (intAugmentation I) ≫
        (mapExtendCanonicalIso (UQ X) I.cocomplex e).hom =
      (sz (S X)).map ((UQ X).map (q X).hom) ≫
        (extendSingleIso e ((UQ X).obj (coefficientLocallyConstantSheaf Q X)) 0 0 rfl).inv ≫
        (rationalAdditiveInjectiveAugmentation X I).hom := by
  let h := intAugmentation_from_isomorphic_coefficient (q X) I
  rw [h]
  exact extendCoefficientAugmentation_precomp (UQ X) (q X).hom ((sn _).map (q X).inv ≫ I.ι)

omit [LocallyPathConnectedSpace X] in
theorem complexAdditiveInjectiveAugmentation_integer [MetrizableSpace X] :
    (singleMapHomologicalComplex (UC X) Z 0).inv.app (standardConstantSheaf X) ≫
        ((UC X).mapHomologicalComplex Z).map
          ((standardConstantToSingularResolution X).hom ≫
            (eqToIso (congrArg ((singularInjectiveResolution X).cocomplex.extend ·)
              embeddingUpIntGE_zero_eq_nat)).hom) ≫
        (mapExtendCanonicalIso (UC X) (singularInjectiveResolution X).cocomplex e).hom =
      (sz (S X)).map ((UC X).map (c X).hom) ≫
        (extendSingleIso e ((UC X).obj (locallyConstantSheaf X)) 0 0 rfl).inv ≫
        (complexAdditiveInjectiveAugmentation X).hom := by
  let a := (singularInjectiveResolution X).ι
  have h := augmentation_change_embedding (c X).hom a embeddingUpIntGE_zero_eq_nat
    (show (ComplexShape.embeddingUpIntGE 0).f 0 = 0 by rfl) (show e.f 0 = 0 from rfl)
  rw [show (standardConstantToSingularResolution X).hom ≫
      (eqToIso (congrArg ((singularInjectiveResolution X).cocomplex.extend ·)
        embeddingUpIntGE_zero_eq_nat)).hom =
      (sz _).map (c X).hom ≫ (extendSingleIso e (locallyConstantSheaf X) 0 0 rfl).inv ≫ extendMap a e from h]
  exact extendCoefficientAugmentation_precomp (UC X) (c X).hom a

#print axioms rationalAdditiveInjectiveAugmentation_integer
#print axioms complexAdditiveInjectiveAugmentation_integer

end
end MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
