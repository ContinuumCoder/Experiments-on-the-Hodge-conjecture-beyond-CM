import MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic
import MumfordUpstream.AbsoluteComplexTopCochains
import MumfordUpstream.LocallyConstantBettiCoefficient
import MumfordUpstream.ResolvedGlobalCoefficientReadout

/-! The locally constant cohomology readout through the same original
injective cochains used by the rational and complex Betti comparisons. -/

namespace MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream MumfordUpstream.AbsoluteAdditiveInjectiveLift
open MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic MumfordUpstream.AbsoluteComplexTopCochains
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.CubicSupportBetti
open MumfordUpstream.ResolvedGlobalCoefficientReadout
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev N := ComplexShape.up ℕ
private abbrev e := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev U (k : Type) [Field k] : ModuleCat.{0} k ⥤ Ab := forget₂ _ _
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev F (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev GC (X : TopCat.{0}) (k : Type) [Field k] :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} k)).obj (op (⊤ : Opens X))
local instance (X : TopCat.{0}) (k : Type) [Field k] : (GC X k).Additive := ⟨by intros; rfl⟩
private abbrev top (X : TopCat.{0}) := TopCat.of (⊤ : Opens X)
private abbrev S (k : Type) [Field k] (X : TopCat.{0}) :=
  Basic.singularCochains (ModuleCat.of k k) (top X)

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

private abbrev UQ := rationalSheafForget X
private abbrev UC := complexSheafUnderlying X
private abbrev q (I : InjectiveResolution (constantRationalSheaf X)) := I.cocomplex
private abbrev c := (singularInjectiveResolution X).cocomplex
private abbrev Mq (I : InjectiveResolution (constantRationalSheaf X)) :=
  ((UQ X).mapHomologicalComplex N).obj (q X I)
private abbrev Mc := ((UC X).mapHomologicalComplex N).obj (c X)

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] in
private theorem deriveReadout {L K : CochainComplex.Plus (A X)}
    (g : L ⟶ K) [IsIso ((Q X).map g)] [K.obj.IsStrictlyGE 0]
    (hK : ∀ j : ℤ, (K.obj.X j).IsFlasque) (n : ℤ) :
    resolvedGlobalHom (Γ X) g n ≫ (F X n).map ((Q X).map g) ≫ (sectionComparison X K n 0 hK).hom = 𝟙 _ := by
  let d := F X n
  let r := sectionComparison X K n 0 hK
  have hr : resolvedGlobalHom (Γ X) g n = r.inv ≫ d.map (inv ((Q X).map g)) := by
    change (_ ≫ _ ≫ _) = (_ ≫ _) ≫ _
    exact (Category.assoc _ _ _).symm
  rw [hr,Category.assoc]
  have hh : d.map (inv ((Q X).map g)) ≫ d.map ((Q X).map g) = 𝟙 _ :=
    (d.mapIso (asIso ((Q X).map g))).inv_hom_id
  rw [reassoc_of% hh,r.inv_hom_id]

theorem rationalBettiToLocallyConstant_injective (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    let a := rationalAdditiveInjectiveAugmentation X I
    letI : IsIso ((Q X).map a) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a
      (rationalAdditiveInjectiveAugmentation_quasiIso X I)
    let W := ((GC X ℚ).mapHomologicalComplex N).obj (q X I)
    let W₀ := ((U ℚ).mapHomologicalComplex N).obj W
    (rationalBettiToLocallyConstant X n).hom =
      (U ℚ).map (homologyMap (openToInjective I (⊤ : Opens X)) n) ≫
        ((W.sc n).mapHomologyIso (U ℚ)).inv ≫
        (W₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap (mapExtendCanonicalIso (Γ X) (Mq X I) e).inv (n : ℤ) ≫
        resolvedGlobalHom (Γ X) a (n : ℤ) := by
  intro a
  let : IsIso ((Q X).map a) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a
    (rationalAdditiveInjectiveAugmentation_quasiIso X I)
  let f := rationalAdditiveInjectiveLift X I
  let J : CochainComplex.Plus (A X) := ⟨(Mq X I).extend e,⟨0,inferInstance⟩⟩
  let g := toInjective (openCochainSingularResolution X) I
  let : (UQ X).PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X
  have hJ : ∀ j, (J.obj.X j).IsFlasque := extendedAdditiveInjectiveFlasque (UQ X) I
  let b := sectionComparison X J (n : ℤ) 0 hJ
  let w := ((GC X ℚ).mapHomologicalComplex N).obj (q X I)
  let w₀ := ((U ℚ).mapHomologicalComplex N).obj w
  let m := (U ℚ).map (homologyMap (openToInjective I (⊤ : Opens X)) n) ≫
    ((w.sc n).mapHomologyIso (U ℚ)).inv ≫
    (w₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (mapExtendCanonicalIso (Γ X) (Mq X I) e).inv (n : ℤ)
  let τ := (F X n).map ((Q X).map a) ≫ b.hom
  have h₁ := rationalBettiToLocallyConstant_lift X n f a (rationalAdditiveInjectiveLift_augmentation X I)
  have h₂ : (rationalBettiToAdditiveSingular X n).hom ≫ (F X n).map ((Q X).map f) ≫ b.hom =
      absoluteOrdinaryCochainToGlobal X ℚ n ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n :=
    absoluteBettiToAdditiveSingular_lift X ℚ _ n f hJ
  have h₃ : absoluteOrdinaryCochainToGlobal X ℚ n ≫
      homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n = m := by
    have h := absoluteOrdinaryCochainToGlobal_lift X ℚ g n
    exact h
  have h₄ : (rationalBettiToLocallyConstant X n).hom ≫ τ = m :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.hom) h₁).trans ((Category.assoc _ _ _).trans (h₂.trans h₃)))
  have h₅ : resolvedGlobalHom (Γ X) a n ≫ τ = 𝟙 _ :=
    deriveReadout X a hJ n
  let iso := ((F X n).mapIso (asIso ((Q X).map a))) ≪≫ b
  letI : Mono τ := show Mono iso.hom from inferInstance
  apply (cancel_mono τ).mp
  change (rationalBettiToLocallyConstant X n).hom ≫ τ = (m ≫ resolvedGlobalHom (Γ X) a n) ≫ τ
  exact h₄.trans ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) h₅).trans (Category.comp_id m))).symm

#print axioms rationalBettiToLocallyConstant_injective

theorem complexBettiToLocallyConstant_injective (n : ℕ) :
    let a := complexAdditiveInjectiveAugmentation X
    letI : IsIso ((Q X).map a) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a
      (complexAdditiveInjectiveAugmentation_quasiIso X)
    let W := ((GC X ℂ).mapHomologicalComplex N).obj (c X)
    let W₀ := ((U ℂ).mapHomologicalComplex N).obj W
    (U ℂ).map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom) n) ≫
      (complexBettiToLocallyConstant X n).hom =
      (U ℂ).map (singularInjectiveSectionsCohomologyIso X n).hom ≫
        ((W.sc n).mapHomologyIso (U ℂ)).inv ≫
        (W₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap (mapExtendCanonicalIso (Γ X) (Mc X) e).inv (n : ℤ) ≫
        resolvedGlobalHom (Γ X) a (n : ℤ) := by
  intro a
  let : IsIso ((Q X).map a) := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a
    (complexAdditiveInjectiveAugmentation_quasiIso X)
  let f := complexAdditiveInjectiveLift X
  let J : CochainComplex.Plus (A X) := ⟨(Mc X).extend e,⟨0,inferInstance⟩⟩
  let g := singularSheafToInjective X
  let z := Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom
  let t := (U ℂ).map (homologyMap z n)
  have hJ : ∀ j, (J.obj.X j).IsFlasque := extendedAdditiveInjectiveFlasque (UC X) (singularInjectiveResolution X)
  let b := sectionComparison X J (n : ℤ) 0 hJ
  let w := ((GC X ℂ).mapHomologicalComplex N).obj (c X)
  let w₀ := ((U ℂ).mapHomologicalComplex N).obj w
  let r := ((w.sc n).mapHomologyIso (U ℂ)).inv ≫
    (w₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (mapExtendCanonicalIso (Γ X) (Mc X) e).inv (n : ℤ)
  let m := (U ℂ).map (singularInjectiveSectionsCohomologyIso X n).hom ≫ r
  let τ := (F X n).map ((Q X).map a) ≫ b.hom
  have h₁ := complexBettiToLocallyConstant_lift X n f a (complexAdditiveInjectiveLift_augmentation X)
  have h₂ : (complexBettiToAdditiveSingular X n).hom ≫ (F X n).map ((Q X).map f) ≫ b.hom =
      absoluteOrdinaryCochainToGlobal X ℂ n ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n :=
    absoluteBettiToAdditiveSingular_lift X ℂ _ n f hJ
  let j := OpenSheafComparison.singularCochainsToOpenSheafSections (ModuleCat.of ℂ ℂ) X ⊤ ≫
    ((GC X ℂ).mapHomologicalComplex N).map g
  have h₃ : absoluteOrdinaryCochainToGlobal X ℂ n ≫
      homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n = (U ℂ).map (homologyMap j n) ≫ r :=
    absoluteOrdinaryCochainToGlobal_lift X ℂ g n
  have hj : z ≫ j = singularToInjectiveSections X := singularToInjectiveSections_eq_top X
  have h₄ : (complexBettiToLocallyConstant X n).hom ≫ τ = (U ℂ).map (homologyMap j n) ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.hom) h₁).trans ((Category.assoc _ _ _).trans (h₂.trans h₃)))
  have h₅ : resolvedGlobalHom (Γ X) a n ≫ τ = 𝟙 _ :=
    deriveReadout X a hJ n
  have ht : t ≫ (U ℂ).map (homologyMap j n) = (U ℂ).map (singularInjectiveSectionsCohomologyIso X n).hom :=
    ((U ℂ).map_comp _ _).symm.trans
      ((congrArg (U ℂ).map (homologyMap_comp z j n)).symm.trans
        (congrArg (fun k => (U ℂ).map (homologyMap k n)) hj))
  let iso := ((F X n).mapIso (asIso ((Q X).map a))) ≪≫ b
  letI : Mono τ := show Mono iso.hom from inferInstance
  apply (cancel_mono τ).mp
  change (t ≫ (complexBettiToLocallyConstant X n).hom) ≫ τ = (m ≫ resolvedGlobalHom (Γ X) a n) ≫ τ
  exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h₄).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) ht).trans
      ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) h₅).trans (Category.comp_id m))).symm)))

#print axioms complexBettiToLocallyConstant_injective

end
end MumfordUpstream.AbsoluteInjectiveLocallyConstantReadout
