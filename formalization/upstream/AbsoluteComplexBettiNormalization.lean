import MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout
import MumfordUpstream.AbsoluteComplexCochainNormalization
import MumfordUpstream.AbsoluteFromNativeStandardTarget

/-! The standard complex absolute comparison through the same linear
injective cochains agrees with the additive locally constant readout. -/

namespace MumfordUpstream.AbsoluteComplexBettiNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream MumfordUpstream.AbsoluteLocallyConstantModel
open MumfordUpstream.AbsoluteAdditiveInjectiveLift MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic
open MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open MumfordUpstream.AbsoluteComplexCochainNormalization MumfordUpstream.SingularResolutionGlobalSections
open MumfordUpstream.ResolvedGlobalCoefficientReadout
open MumfordUpstream.AbsoluteFromNativeStandardTarget MumfordUpstream.LocallyConstantAbsoluteTarget
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 160000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev U := complexSheafUnderlying
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev G (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev T (X : TopCat.{0}) := FlasqueBiproduct.sections (⊤ : Opens X)
private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (T X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Qc (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev F₀ (X : TopCat.{0}) (n : ℤ) := (Γ₀ X).rightDerivedFunctorPlus ⋙ H n
private abbrev τ (X : TopCat.{0}) := globalSectionsTopIso X

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

private abbrev I := (singularInjectiveResolution X).cocomplex
private abbrev a := standardConstantToSingularResolution X
private abbrev b := complexAdditiveInjectiveAugmentation X
private abbrev J₀ : CochainComplex.Plus (S X) := ⟨(I X).extend E,⟨0,inferInstance⟩⟩
private abbrev J : CochainComplex.Plus (S X) := ⟨(I X).extend e,⟨0,inferInstance⟩⟩
private abbrev M : CochainComplex.Plus (A X) :=
  ⟨(((U X).mapHomologicalComplex N).obj (I X)).extend e,⟨0,inferInstance⟩⟩
private abbrev d : J₀ X ≅ J X := (CochainComplex.Plus.fullyFaithfulι (S X)).preimageIso
  (eqToIso (congrArg ((I X).extend ·) embeddingUpIntGE_zero_eq_nat))
private abbrev a₁ := a X ≫ (d X).hom
private abbrev u := (singleCoefficientAdapter (U X) (complexAbsoluteLocallyConstantIso X)).hom
private abbrev vIso : (U X).mapCochainComplexPlus.obj (J X) ≅ M X :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso (mapExtendCanonicalIso (U X) (I X) e)
private abbrev v := (vIso X).hom

private theorem complexAugmentationSquare :
    (U X).mapCochainComplexPlus.map (a₁ X) ≫ v X = u X ≫ b X := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let p := (singleMapHomologicalComplex (U X) Z 0).app (standardConstantSheaf X)
  let s := (CochainComplex.singleFunctor (A X) 0).map ((U X).map (complexAbsoluteLocallyConstantIso X).hom)
  let y := (extendSingleIso e ((U X).obj (locallyConstantSheaf X)) 0 0 rfl).inv
  change ((U X).mapHomologicalComplex Z).map
      ((a X).hom ≫ (eqToIso (congrArg ((I X).extend ·) embeddingUpIntGE_zero_eq_nat)).hom) ≫
        (mapExtendCanonicalIso (U X) (I X) e).hom =
    (p.hom ≫ s ≫ y) ≫ (b X).hom
  apply (cancel_epi p.inv).mp
  calc
    _ = s ≫ y ≫ (b X).hom := complexAdditiveInjectiveAugmentation_integer X
    _ = _ := by simp only [Category.assoc,p.inv_hom_id_assoc]

private abbrev W := ((T X).mapHomologicalComplex N).obj (I X)
private abbrev β (n : ℕ) :=
  ((W X).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (complexOrdinaryTopCochainIso (I X) e).inv (n : ℤ)

private theorem nativeResolutionReadout (n : ℕ) :
    letI : IsIso ((Qc X).map (a₁ X)) := by
      let : IsIso ((Qc X).map (a X)) := standardConstantToSingularResolution_isIso (T := X)
      dsimp only [a₁]
      rw [(Qc X).map_comp]
      infer_instance
    (singularGlobalComparison (T := X) n).inv =
      (singularInjectiveSectionsCohomologyIso X n).hom ≫ β X n ≫
        resolvedGlobalHom (G X) (a₁ X) (n : ℤ) := by
  let : IsIso ((Qc X).map (a X)) := standardConstantToSingularResolution_isIso (T := X)
  let : IsIso ((Qc X).map (a₁ X)) := by rw [show a₁ X = a X ≫ (d X).hom from rfl, (Qc X).map_comp]; infer_instance
  have h := singularGlobalComparison_inv_readout (T := X) n
  let g := homologyMap (((G X).mapCochainComplexPlus.map (d X).hom).hom) (n : ℤ)
  let β₀ := ((W X).extendHomologyIso E (j := n) (j' := (n : ℤ)) (by simp [E])).inv ≫
    homologyMap (singularInjectiveTopCochainIso (T := X)).inv (n : ℤ)
  have h₁ : (singularGlobalComparison (T := X) n).inv =
      (singularInjectiveSectionsCohomologyIso X n).hom ≫ β₀ ≫ resolvedGlobalHom (G X) (a X) (n : ℤ) := by
    have h₀ : (singularInjectiveTopReadout (T := X) n).inv =
        β₀ ≫ (DerivedCategory.homologyFunctorFactors C (n : ℤ)).inv.app
          ((G X).mapCochainComplexPlus.obj (J₀ X)).obj := by
      change _ = β₀ ≫ _
      rfl
    rw [h,h₀]
    simp only [resolvedGlobalHom,Category.assoc]
    rfl
  have h₂ : β₀ ≫ g = β X n := by
    let z := (eqToIso (congrArg ((I X).extend ·) embeddingUpIntGE_zero_eq_nat)).hom
    let z₀ := ((W X).extendHomologyIso E (j := n) (j' := (n : ℤ)) (by simp)).inv
    let z₁ := ((G X).mapHomologicalComplex Z).map z
    have hz : (d X).hom.hom = z := rfl
    have hg : g = homologyMap z₁ (n : ℤ) :=
      congrArg (fun m => homologyMap (((G X).mapHomologicalComplex Z).map m) (n : ℤ)) hz
    let A₀ := ((G X).mapCochainComplexPlus.obj (J₀ X)).obj
    let B₀ := (W X).extend E
    have hb : β₀ = z₀ ≫ homologyMap (complexOrdinaryTopCochainIso (I X) E).inv (n : ℤ) :=
      congrArg (fun m : A₀ ≅ B₀ => z₀ ≫ homologyMap m.inv (n : ℤ))
        (complexInjectiveTopCochainIso_eq (X := X))
    exact (congrArg (· ≫ g) hb).trans ((congrArg ((z₀ ≫
      homologyMap (complexOrdinaryTopCochainIso (I X) E).inv n) ≫ ·) hg).trans
      ((Category.assoc _ _ _).trans
        (complexTopCochainEmbeddingChange (I X) embeddingUpIntGE_zero_eq_nat n (by simp) rfl)))
  rw [h₁,resolvedGlobalHom_resolutionIso (G X) (a X) (a₁ X) (d X) rfl]
  rw [← Category.assoc β₀,h₂]

theorem complexAbsoluteFromNative_eq (n : ℕ) :
    (complexAbsoluteFromNative X n).hom =
      V.map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom) n) ≫
        (complexBettiToLocallyConstant X n).hom := by
  let a₀ := a₁ X
  let b₀ := b X
  let u₀ := u X
  let v₀ := v X
  let R := ((G X).mapCochainComplexPlus.obj (J X)).obj
  let ψ := forgetSectionsIso X
  let q := complexUnderlyingHypercohomologyIso X (singleZero (standardConstantSheaf X)) (n : ℤ)
  let t := (mapCochainComplexPlusCompNatIso (G X) V ψ).hom.app (J X)
  let c := (F₀ X n).map ((Q X).map u₀)
  let τ₀ := (H n).map ((rightDerivedNatIso (τ X)).hom.app ((Q X).obj (complexLocallyConstantComplex X)))
  let : IsIso ((Qc X).map a₀) := by
    let : IsIso ((Qc X).map (a X)) := standardConstantToSingularResolution_isIso (T := X)
    change IsIso ((Qc X).map (a X ≫ (d X).hom))
    rw [(Qc X).map_comp]
    infer_instance
  let : IsIso ((Q X).map b₀) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) b₀
    (complexAdditiveInjectiveAugmentation_quasiIso X)
  have h₁ : V.map (resolvedGlobalHom (G X) a₀ n) ≫ q.hom ≫ c =
      ((R.sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap t.hom (n : ℤ) ≫
        homologyMap (((Γ₀ X).mapCochainComplexPlus.map v₀).hom) (n : ℤ) ≫
        resolvedGlobalHom (Γ₀ X) b₀ n :=
    resolvedGlobalHom_coefficient (U X) (G X) (Γ₀ X) V ψ a₀ b₀ u₀ v₀ (complexAugmentationSquare X) n
  have h₂ := nativeResolutionReadout X n
  let w := ((R.sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap t.hom (n : ℤ) ≫
    homologyMap (((Γ₀ X).mapCochainComplexPlus.map v₀).hom) (n : ℤ)
  let w' := homologyMap ((NatIso.mapHomologicalComplex (τ X) Z).hom.app (M X).obj) (n : ℤ)
  let J₁ := (W X)
  let J₂ := (V.mapHomologicalComplex N).obj J₁
  let κ := ((J₁.sc n).mapHomologyIso V).inv ≫
    (J₂.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (mapExtendCanonicalIso (Γ X) (((U X).mapHomologicalComplex N).obj (I X)) e).inv (n : ℤ)
  have h₃ : resolvedGlobalHom (Γ₀ X) b₀ n ≫ τ₀ = w' ≫ resolvedGlobalHom (Γ X) b₀ n :=
    resolvedGlobalHom_sectionsIso (Γ₀ X) (Γ X) (τ X) b₀ n
  have h₄ : V.map (β X n) ≫ w ≫ w' = κ := by
    let a := ((R.sc (n : ℤ)).mapHomologyIso V).inv
    let b := homologyMap t.hom (n : ℤ)
    let c := homologyMap (((Γ₀ X).mapCochainComplexPlus.map v₀).hom) (n : ℤ)
    let j := (mapExtendCanonicalIso (U X) (I X) e).hom
    let c' := homologyMap (((Γ₀ X).mapHomologicalComplex Z).map j) (n : ℤ)
    have hc : c = c' := rfl
    have h' : V.map (β X n) ≫ a ≫ b ≫ c' ≫ w' = κ := complexCochainCoefficient_readout (I X) n
    have h : V.map (β X n) ≫ a ≫ b ≫ c ≫ w' = κ :=
      (congrArg (fun m => V.map (β X n) ≫ a ≫ b ≫ m ≫ w') hc).trans h'
    exact (congrArg (V.map (β X n) ≫ ·) ((Category.assoc a (b ≫ c) w').trans
      (congrArg (a ≫ ·) (Category.assoc b c w')))).trans h
  let x := V.map (singularInjectiveSectionsCohomologyIso X n).hom
  have h₅ : _ = x ≫ κ ≫ resolvedGlobalHom (Γ X) b₀ n := complexBettiToLocallyConstant_injective X n
  change V.map (singularGlobalComparison (T := X) n).inv ≫ q.hom ≫ c ≫ τ₀ = _
  calc
    _ = x ≫ V.map (β X n) ≫ (V.map (resolvedGlobalHom (G X) a₀ n) ≫ q.hom ≫ c) ≫ τ₀ := by
      rw [h₂]
      simp only [V.map_comp,Category.assoc]
      rfl
    _ = x ≫ V.map (β X n) ≫ w ≫ resolvedGlobalHom (Γ₀ X) b₀ n ≫ τ₀ := by
      rw [h₁]
      simp only [w,Category.assoc]
    _ = x ≫ (V.map (β X n) ≫ w ≫ w') ≫ resolvedGlobalHom (Γ X) b₀ n := by
      rw [h₃]
      simp only [Category.assoc]
    _ = _ := (congrArg (fun m => x ≫ m ≫ resolvedGlobalHom (Γ X) b₀ n) h₄).trans h₅.symm

#print axioms complexAbsoluteFromNative_eq

theorem complexAbsoluteStandard_eq (n : ℕ) :
    (complexAbsoluteStandardFromNative X n).hom ≫ (complexAbsoluteTargetIso X n).hom =
      V.map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom) n) ≫
        (complexBettiToLocallyConstant X n).hom :=
  (congrArg Iso.hom (complexAbsoluteFromNative_standard X n)).symm.trans (complexAbsoluteFromNative_eq X n)

#print axioms complexAbsoluteStandard_eq

end
end MumfordUpstream.AbsoluteComplexBettiNormalization
