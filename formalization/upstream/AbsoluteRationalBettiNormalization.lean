import MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout
import MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
import MumfordUpstream.AbsoluteRationalCochainNormalization

/-! The actual rational total-space Betti comparison equals the additive
locally constant readout, retaining the map from whole-space cochains. -/

namespace MumfordUpstream.AbsoluteRationalBettiNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveFiberStalk
open Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk MumfordUpstream.CurveBettiGlobalComparison
open Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream MumfordUpstream.AbsoluteLocallyConstantModel
open MumfordUpstream.AbsoluteAdditiveInjectiveLift MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic
open MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open MumfordUpstream.AbsoluteRationalCochainNormalization MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.ResolvedGlobalCoefficientReadout MumfordUpstream.IntegerResolutionAugmentation
open MumfordUpstream.DerivedCoefficientGlobalReadout
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev U := Mumford.RationalCoefficientSheaves.rationalSheafForget
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev G := rationalGlobalSections
private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev k := ModuleCat.of ℚ ℚ

local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (U X).PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Qc (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev F (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n

variable {X : TopCat.{0}} [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
  [MetrizableSpace X] (I : InjectiveResolution (constantRationalSheaf X))

private abbrev η := constantModuleIso X k
private abbrev a := intAug I
private abbrev b := rationalAdditiveInjectiveAugmentation X I
private abbrev J := injectiveResolutionPlus I
private abbrev u := (singleCoefficientAdapter (U X) η).hom
private abbrev J₀ : CochainComplex.Plus (A X) :=
  ⟨(((U X).mapHomologicalComplex N).obj I.cocomplex).extend E,⟨0,inferInstance⟩⟩
private abbrev vIso : (U X).mapCochainComplexPlus.obj (J I) ≅ J₀ I :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso (mapExtendCanonicalIso (U X) I.cocomplex E)
private abbrev v := (vIso I).hom

private theorem rationalAugmentationSquare :
    (U X).mapCochainComplexPlus.map (a I) ≫ v I = u (X := X) ≫ b I := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let p := (singleMapHomologicalComplex (U X) Z 0).app (constantRationalSheaf X)
  let s := (CochainComplex.singleFunctor (A X) 0).map ((U X).map η.hom)
  let y := (extendSingleIso E ((U X).obj (coefficientLocallyConstantSheaf k X)) 0 0 rfl).inv
  change ((U X).mapHomologicalComplex Z).map (intAugmentation I) ≫
      (mapExtendCanonicalIso (U X) I.cocomplex E).hom =
    (p.hom ≫ s ≫ y) ≫ (b I).hom
  apply (cancel_epi p.inv).mp
  calc
    _ = s ≫ y ≫ (b I).hom := rationalAdditiveInjectiveAugmentation_integer X I
    _ = _ := by simp only [Category.assoc,p.inv_hom_id_assoc]

#print axioms rationalAugmentationSquare

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] in
private theorem nativeResolutionReadout (n : ℕ) :
    (resolutionIntegerCohomologyIso (X := X) I n).hom = resolvedGlobalHom (G X) (a I) (n : ℤ) := by
  let H₀ := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let Rd := (G X).rightDerivedFunctorPlus
  let p := (DerivedCategory.homologyFunctorFactors C (n : ℤ)).inv.app
    ((G X).mapCochainComplexPlus.obj (J I)).obj
  let u := (G X).rightDerivedFunctorPlusUnit.app (J I)
  let s := inv ((Qc X).map (a I))
  have hs : (resolutionDerivedGlobalIso (X := X) I).hom = u ≫ Rd.map s :=
    resolutionDerivedGlobalIso_hom_unit (X := X) I
  change p ≫ H₀.map (resolutionDerivedGlobalIso (X := X) I).hom = p ≫ H₀.map u ≫ H₀.map (Rd.map s)
  exact congrArg (p ≫ ·) ((congrArg H₀.map hs).trans (H₀.map_comp u (Rd.map s)))

#print axioms nativeResolutionReadout

theorem rationalAbsoluteFromNative_eq {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (rationalAbsoluteFromNative f I n).hom =
      V.map (singularCohomologyPresheafTopIso k X n).inv ≫ (rationalBettiToLocallyConstant X n).hom := by
  let s := singularCohomologyPresheafTopIso k X n
  let p := homologyMap (openToInjective I (⊤ : Opens X)) n
  let W := rationalSheafSectionsComplex (⊤ : Opens X) I.cocomplex
  let R := ((G X).mapCochainComplexPlus.obj (J I)).obj
  let r := (W.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ)
  let ψ := rationalCoefficientsGlobalIso X
  let t := (mapCochainComplexPlusCompNatIso (G X) V ψ).hom.app (J I)
  let a₀ := a I
  let b₀ := b I
  let u₀ := u (X := X)
  let v₀ := v I
  let : IsIso ((Q X).map b₀) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) b₀
    (rationalAdditiveInjectiveAugmentation_quasiIso X I)
  let q₀ := exactGlobalReadout (U X) (G X) (Γ X) V ψ (one (constantRationalSheaf X)) n
  let d := F X n
  have h₁ : (totalBettiSheafIso f I n).hom = s.inv ≫ p ≫ r ≫ resolvedGlobalHom (G X) a₀ n := by
    let u := (W.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv
    let v := homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ)
    let q := (resolutionIntegerCohomologyIso I n).hom
    have hn : (totalBettiSheafIso f I n).hom = s.inv ≫ p ≫ u ≫ v ≫ q :=
      totalBettiSheafIso_normalized_top f I n
    have hc : u ≫ v ≫ q = r ≫ resolvedGlobalHom (G X) a₀ n :=
      (Category.assoc u v q).symm.trans (congrArg (r ≫ ·) (nativeResolutionReadout I n))
    exact hn.trans (congrArg (fun m => s.inv ≫ p ≫ m) hc)
  have h₂ : V.map (resolvedGlobalHom (G X) a₀ n) ≫ q₀.hom ≫ d.map ((Q X).map u₀) =
      ((R.sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap t.hom (n : ℤ) ≫
        homologyMap (((Γ X).mapCochainComplexPlus.map v₀).hom) (n : ℤ) ≫
        resolvedGlobalHom (Γ X) b₀ n :=
    resolvedGlobalHom_coefficient (U X) (G X) (Γ X) V ψ a₀ b₀ u₀ v₀ (rationalAugmentationSquare I) n
  let Z₀ := ((R.sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap t.hom (n : ℤ) ≫
    homologyMap (((Γ X).mapCochainComplexPlus.map v₀).hom) (n : ℤ)
  let I₀ := ((U X).mapHomologicalComplex N).obj I.cocomplex
  let W₀ := (V.mapHomologicalComplex N).obj W
  let κ := ((W.sc n).mapHomologyIso V).inv ≫
    (W₀.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (mapExtendCanonicalIso (Γ X) I₀ E).inv (n : ℤ)
  have h₃ : V.map r ≫ Z₀ = κ := rationalInjectiveCochainCoefficient_readout I n
  have h₄ : (rationalBettiToLocallyConstant X n).hom =
      V.map p ≫ κ ≫ resolvedGlobalHom (Γ X) b₀ n := rationalBettiToLocallyConstant_injective X I n
  change V.map (totalBettiSheafIso f I n).hom ≫ q₀.hom ≫ d.map ((Q X).map u₀) = _
  calc
    _ = V.map s.inv ≫ V.map p ≫ V.map r ≫
        (V.map (resolvedGlobalHom (G X) a₀ n) ≫ q₀.hom ≫ d.map ((Q X).map u₀)) := by
      rw [h₁]
      simp only [V.map_comp,Category.assoc]
    _ = V.map s.inv ≫ V.map p ≫ (V.map r ≫ Z₀) ≫ resolvedGlobalHom (Γ X) b₀ n := by
      rw [h₂]
      simp only [Z₀,Category.assoc]
    _ = _ := (congrArg (fun z => V.map s.inv ≫ V.map p ≫ z ≫ resolvedGlobalHom (Γ X) b₀ n) h₃).trans
      (congrArg (V.map s.inv ≫ ·) h₄.symm)

#print axioms rationalAbsoluteFromNative_eq

end
end MumfordUpstream.AbsoluteRationalBettiNormalization
