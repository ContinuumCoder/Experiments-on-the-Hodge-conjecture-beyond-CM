import MumfordUpstream.AbsoluteLocallyConstantModel
import MumfordUpstream.DerivedGlobalScalarShift
import MumfordUpstream.RationalDerivedGlobalScalarDeck
import MumfordUpstream.RationalClosedShiftComparisons

/-! Identify the standard degree-zero target adapters with the scalar
comparisons used in closed-support transport. -/

namespace MumfordUpstream.AbsoluteFromNativeStandardTarget

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic Mumford.CurveFiberStalk
open MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream MumfordUpstream.AbsoluteLocallyConstantModel
open MumfordUpstream.LocallyConstantAbsoluteTarget MumfordUpstream.SingularResolutionGlobalSections
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.DerivedGlobalScalarShift
open MumfordUpstream.RationalDerivedGlobalScalarDeck MumfordUpstream.DerivedCoefficientGlobalReadout
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev R := ModuleCat.{0} ℚ
private abbrev C := ModuleCat.{0} ℂ
private abbrev Q (X : TopCat.{0}) := X.Sheaf R
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev G (X : TopCat.{0}) := rationalGlobalSections X
private abbrev UQ : R ⥤ Ab := forget₂ _ _
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev F := rationalSheafForget

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (Q X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).right_adjoint_additive
local instance (X : TopCat.{0}) : (F X).PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X

private abbrev QA (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev QQ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := Q X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n

theorem rationalExactGlobalReadout_eq (X : TopCat.{0}) (K : CochainComplex.Plus (Q X)) (n : ℤ) :
    exactGlobalReadout (F X) (G X) (Γ X) UQ (rationalCoefficientsGlobalIso X) K n =
      (scalarGlobalCohomologyIso (F X) (G X) (Γ X) UQ (forgetDerivedGammaIso X).symm n ((QQ X).obj K)).symm ≪≫
        (H n).mapIso ((Γ X).rightDerivedFunctorPlus.mapIso
          (@asIso _ _ _ _ ((F X).rightDerivedFunctorPlusUnit.app K)
            (isIso_rightDerivedUnit_of_exact (F X) K)).symm) := by
  apply Iso.ext
  have h : rationalDerivedGlobalScalarIso X = forgetDerivedGammaIso X := rfl
  have h₀ : rationalDerivedGlobalScalarIso X =
      MumfordUpstream.DerivedExactCoefficientGlobalSquare.derivedExactCoefficientGammaIso
        (F X) (G X) (Γ X) UQ (rationalCoefficientsGlobalIso X) := rfl
  simp only [exactGlobalReadout,scalarGlobalCohomologyIso,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,
    Functor.mapIso_hom,Functor.mapIso_inv,Functor.map_comp,Category.assoc,← h₀,h]
  rfl

def complexAbsoluteStandardFromNative (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (n : ℕ) :=
  let L := standardConstantSheaf X
  let s₀ : CochainComplex.Plus (S X) := singleZero L
  let s : (complexSheafUnderlying X).mapCochainComplexPlus.obj s₀ ≅
      ⟨(CochainComplex.singleFunctor (A X) 0).obj ((complexSheafUnderlying X).obj L),⟨0,inferInstance⟩⟩ :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      ((singleMapHomologicalComplex (complexSheafUnderlying X) (.up ℤ) 0).app L)
  UC.mapIso (singularGlobalComparison (T := X) n).symm ≪≫
    complexUnderlyingHypercohomologyIso X s₀ n ≪≫
    (H n).mapIso ((Γ₀ X).rightDerivedFunctorPlus.mapIso ((QA X).mapIso s))

theorem complexAbsoluteFromNative_standard (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) :
    complexAbsoluteFromNative X n = complexAbsoluteStandardFromNative X n ≪≫ complexAbsoluteTargetIso X n := by
  apply Iso.ext
  let U := complexSheafUnderlying X
  let L := standardConstantSheaf X
  let p := complexAbsoluteLocallyConstantIso X
  let K := singleZero L
  let one (T : A X) : CochainComplex.Plus (A X) :=
    ⟨(CochainComplex.singleFunctor (A X) 0).obj T,⟨0,inferInstance⟩⟩
  let s₀ : U.mapCochainComplexPlus.obj K ≅ one (U.obj L) :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      ((singleMapHomologicalComplex U (.up ℤ) 0).app L)
  let a : one (U.obj L) ⟶ one _ := ⟨(CochainComplex.singleFunctor (A X) 0).map (U.map p.hom)⟩
  let b := (extendedOneIso (U.obj (locallyConstantSheaf X))).inv
  have hs : (singleCoefficientAdapter U p).hom = s₀.hom ≫ a ≫ b := rfl
  let Q₀ := QA X
  let F₀ := (Γ₀ X).rightDerivedFunctorPlus ⋙ H n
  have ht : F₀.map (Q₀.map (singleCoefficientAdapter U p).hom) =
      F₀.map (Q₀.map s₀.hom) ≫ F₀.map (Q₀.map a) ≫ F₀.map (Q₀.map b) := by
    rw [hs,Q₀.map_comp,Q₀.map_comp,F₀.map_comp,F₀.map_comp]
  simp only [complexAbsoluteFromNative,complexAbsoluteStandardFromNative,complexAbsoluteTargetIso,
    additiveAbsoluteTargetIso,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  let r := UC.map (singularGlobalComparison (T := X) n).symm.hom ≫
    (complexUnderlyingHypercohomologyIso X K (n : ℤ)).hom
  let t := (H n).map ((rightDerivedNatIso (globalSectionsTopIso X)).hom.app (Q₀.obj (complexLocallyConstantComplex X)))
  change r ≫ (F₀.map (Q₀.map (singleCoefficientAdapter U p).hom) ≫ t) =
    r ≫ (F₀.map (Q₀.map s₀.hom) ≫ F₀.map (Q₀.map a) ≫ F₀.map (Q₀.map b) ≫ t)
  exact congrArg (r ≫ ·) ((congrArg (· ≫ t) ht).trans
    ((Category.assoc _ _ _).trans (congrArg (F₀.map (Q₀.map s₀.hom) ≫ ·) (Category.assoc _ _ _))))

#print axioms rationalExactGlobalReadout_eq
#print axioms complexAbsoluteFromNative_standard

theorem rationalAbsoluteFromNative_scalar {X Y : TopCat.{0}} (f : X ⟶ Y) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    let L := constantRationalSheaf X
    let p := (F X).mapIso (constantModuleIso X (ModuleCat.of ℚ ℚ))
    rationalAbsoluteFromNative f I n =
      UQ.mapIso (totalBettiSheafIso f I n) ≪≫
      (scalarGlobalCohomologyIso (F X) (G X) (Γ X) UQ (forgetDerivedGammaIso X).symm n
        ((DerivedCategory.Plus.singleFunctor (Q X) 0).obj L)).symm ≪≫
      (H n).mapIso ((Γ X).rightDerivedFunctorPlus.mapIso
        (rightDerivedSingleTransport (F X) p 0 ≪≫
          (QA X).mapIso (extendedOneIso ((F X).obj (coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) X))).symm)) := by
  dsimp only
  let L := constantRationalSheaf X
  let p := (F X).mapIso (constantModuleIso X (ModuleCat.of ℚ ℚ))
  let K := one L
  let a := (singleMapHomologicalComplex (F X) (.up ℤ) 0).app L
  let K₀ : CochainComplex.Plus (A X) :=
    ⟨(CochainComplex.singleFunctor (A X) 0).obj ((F X).obj
      (coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) X)),⟨0,inferInstance⟩⟩
  let u : (F X).mapCochainComplexPlus.obj K ≅ K₀ :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      (a ≪≫ (CochainComplex.singleFunctor (A X) 0).mapIso p)
  let b := (extendedOneIso ((F X).obj (coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) X))).symm
  let Q₀ := QA X
  let s := singleCoefficientAdapter (F X) (constantModuleIso X (ModuleCat.of ℚ ℚ))
  let x := @asIso _ _ _ _ ((F X).rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact (F X) K)
  have hs : (s.hom) = u.hom ≫ b.hom := rfl
  have hw : (rightDerivedSingleTransport (F X) p 0).hom = x.inv ≫ Q₀.map u.hom := rfl
  let γ := (Γ X).rightDerivedFunctorPlus
  let W := UQ.mapIso (totalBettiSheafIso f I n)
  let β := (scalarGlobalCohomologyIso (F X) (G X) (Γ X) UQ (forgetDerivedGammaIso X).symm n
    ((QQ X).obj K)).symm
  let u₀ := (H n).mapIso (γ.mapIso x.symm)
  let s₀ := (H n).mapIso (γ.mapIso (Q₀.mapIso s))
  have h₁ : rationalAbsoluteFromNative f I n = W ≪≫ (β ≪≫ u₀) ≪≫ s₀ :=
    congrArg (fun m => W ≪≫ m ≪≫ s₀) (rationalExactGlobalReadout_eq X K n)
  have h₂ : u₀ ≪≫ s₀ = (H n).mapIso (γ.mapIso (rightDerivedSingleTransport (F X) p 0 ≪≫ Q₀.mapIso b)) := by
    apply Iso.ext
    let G₀ := γ ⋙ H n
    change G₀.map x.inv ≫ G₀.map (Q₀.map s.hom) =
      G₀.map ((rightDerivedSingleTransport (F X) p 0).hom ≫ Q₀.map b.hom)
    rw [hs, hw, Q₀.map_comp]
    let m := Q₀.map u.hom
    let k := Q₀.map b.hom
    calc
      _ = G₀.map x.inv ≫ G₀.map m ≫ G₀.map k :=
        congrArg (G₀.map x.inv ≫ ·) (G₀.map_comp m k)
      _ = (G₀.map x.inv ≫ G₀.map m) ≫ G₀.map k := (Category.assoc _ _ _).symm
      _ = G₀.map (x.inv ≫ m) ≫ G₀.map k :=
        congrArg (· ≫ G₀.map k) (G₀.map_comp x.inv m).symm
      _ = _ := (G₀.map_comp (x.inv ≫ m) k).symm
  exact h₁.trans ((show W ≪≫ (β ≪≫ u₀) ≪≫ s₀ = W ≪≫ β ≪≫ (u₀ ≪≫ s₀) from
    (Iso.trans_assoc β u₀ s₀) |> congrArg (W ≪≫ ·)).trans (congrArg (fun m => W ≪≫ β ≪≫ m) h₂))

#print axioms rationalAbsoluteFromNative_scalar

end
end MumfordUpstream.AbsoluteFromNativeStandardTarget
