import MumfordUpstream.ComplexSingularSupportDerived
import MumfordUpstream.SingularSheafPullback
import OAI.AlgebraicTopology.Support.SheafCohomology

/-! The prescribed constant augmentation of the native additive
complex singular model commutes with geometric restriction. -/

namespace MumfordUpstream.ComplexSingularAugmentationOpen

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.SingularSheafPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev M := ModuleCat.of ℂ ℂ
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Cst (X : TopCat.{0}) := (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℂ)
private abbrev U (X : TopCat.{0}) := toSheafify (J X) (Cst X)
private abbrev S (X : TopCat.{0}) := singularCochainDegreePresheaf M X 0
private abbrev v (X : TopCat.{0}) := Functor.whiskerRight (toSheafify (J X) (S X)) V
private abbrev a (X : TopCat.{0}) := Augmentation.Comparison.locallyConstantSingularAugmentation X
private abbrev k (X : TopCat.{0}) := Functor.whiskerRight (constantToLocallyConstant X ≫ a X) V

private theorem constantZeroPresheaf_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    k Y ≫ Functor.whiskerRight (singularPresheafDegreePullback M f 0) V =
      Functor.whiskerLeft (Opens.map f).op (k X) := by
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro r
  let g := inverseImageOpenMap f W.unop
  let s := LocallyConstant.const (↥(W.unop)) (r : ℂ)
  have h := Augmentation.locallyConstantToSingularZero_naturality M g
  exact (ConcreteCategory.congr_hom h s).symm

private theorem constantAugmentationNat_unit (X : TopCat.{0}) :
    U X ≫ ((complexSingularAugmentationNat X).f 0).hom = k X ≫ v X := by
  let c := Functor.whiskerRight (constantToLocallyConstant X) V
  let ℓ := Functor.whiskerRight (a X) V
  let t := Functor.whiskerRight (SheafResolution.locallyConstantSingularSheafAugmentation X).hom V
  let i := (complexSingularConstantIso X).hom.hom
  have h₁ : U X ≫ i = c := complexSingularConstantIso_unit X
  have h₂ : t = ℓ ≫ v X :=
    (congrArg (fun m => Functor.whiskerRight m V)
      (SheafResolution.locallyConstantSingularSheafAugmentation_hom X)).trans (Functor.whiskerRight_comp _ _ _)
  have h₃ : k X = c ≫ ℓ := Functor.whiskerRight_comp _ _ _
  have h₄ : ((complexSingularAugmentationNat X).f 0).hom = i ≫ t :=
    congrArg (TopCat.Sheaf.forget Ab X).map (complexSingularAugmentationNat_f_zero X)
  calc
    _ = U X ≫ (i ≫ t) := congrArg (U X ≫ ·) h₄
    _ = c ≫ t := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) h₁)
    _ = (c ≫ ℓ) ≫ v X := (congrArg (c ≫ ·) h₂).trans (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ v X) h₃.symm

theorem complexSingularAugmentationNat_f_zero_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (complexSingularAugmentationNat Y).f 0 ≫
        (sheafForget Y).map (singularSheafDegreePullback M f 0) =
      constantRestriction f (AddCommGrpCat.of ℂ) ≫
        (TopCat.Sheaf.pushforward Ab f).map ((complexSingularAugmentationNat X).f 0) := by
  let P := TopCat.Presheaf.pushforward Ab f
  let a₀ := ((complexSingularAugmentationNat Y).f 0).hom
  let b₀ := ((complexSingularAugmentationNat X).f 0).hom
  let p := Functor.whiskerRight (singularSheafDegreePullback M f 0).hom V
  let q := Functor.whiskerRight (singularPresheafDegreePullback M f 0) V
  let r := (constantRestriction f (AddCommGrpCat.of ℂ)).hom
  have hp : v Y ≫ p = q ≫ P.map (v X) :=
    congrArg (fun x => Functor.whiskerRight x V) (singularSheafDegreePullback_unit M f 0)
  have hq : U Y ≫ r = P.map (U X) := toSheafify_constantRestriction f (AddCommGrpCat.of ℂ)
  have h₀ : U Y ≫ a₀ = k Y ≫ v Y := constantAugmentationNat_unit Y
  have h₁ : U X ≫ b₀ = k X ≫ v X := constantAugmentationNat_unit X
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact ((TopCat.Sheaf.pushforward Ab f).obj ((sheafForget X).obj ((SheafResolution.singularSheafComplex X).X 0))).property
  change U Y ≫ (a₀ ≫ p) = U Y ≫ (r ≫ P.map b₀)
  calc
    _ = (U Y ≫ a₀) ≫ p := (Category.assoc _ _ _).symm
    _ = (k Y ≫ v Y) ≫ p := congrArg (· ≫ p) h₀
    _ = k Y ≫ q ≫ P.map (v X) := (Category.assoc _ _ _).trans (congrArg (k Y ≫ ·) hp)
    _ = P.map (k X ≫ v X) := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.map (v X)) (constantZeroPresheaf_pullback f)).trans (P.map_comp _ _).symm)
    _ = P.map (U X ≫ b₀) := congrArg P.map h₁.symm
    _ = U Y ≫ (r ≫ P.map b₀) := (P.map_comp _ _).trans
      ((congrArg (· ≫ P.map b₀) hq.symm).trans (Category.assoc _ _ _))

#print axioms complexSingularAugmentationNat_f_zero_pullback

end
end MumfordUpstream.ComplexSingularAugmentationOpen
