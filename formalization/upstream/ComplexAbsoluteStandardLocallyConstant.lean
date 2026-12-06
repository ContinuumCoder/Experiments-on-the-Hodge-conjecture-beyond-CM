import MumfordUpstream.ComplexAbsoluteInjectiveBetti
import MumfordUpstream.AbsoluteComplexBettiNormalization
import MumfordUpstream.AdditiveNativeHolomorphicConstants

/-! The standard absolute comparison on a smooth open can use either
the additive constant object or the locally constant resolution. -/

namespace MumfordUpstream.ComplexAbsoluteInjectiveBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.AbsoluteLocallyConstantModel MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.AbsoluteFromNativeStandardTarget MumfordUpstream.AbsoluteComplexBettiNormalization
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.IntegerResolutionAugmentation
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab₀ := AddCommGrpCat.{0}
private abbrev C₀ := ModuleCat.{0} ℂ
private abbrev UC : C₀ ⥤ Ab₀ := forget₂ _ _
private abbrev A₀ (X : TopCat.{0}) := X.Sheaf Ab₀
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab₀
private abbrev ΓT (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance (X : TopCat.{0}) : HasDerivedCategory (A₀ X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab₀ := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab₀).right_adjoint_additive
local instance (X : TopCat.{0}) : (ΓT X).Additive := ⟨by intros; rfl⟩
private abbrev Q₀ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A₀ X)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor Ab₀ (n : ℤ)
private abbrev R (X : TopCat.{0}) (n : ℕ) := (ΓT X).rightDerivedFunctorPlus ⋙ H n
private abbrev R₀ (X : TopCat.{0}) (n : ℕ) := (Γ₀ X).rightDerivedFunctorPlus ⋙ H n
private abbrev τ (X : TopCat.{0}) := rightDerivedNatIso (globalSectionsTopIso X)
private abbrev typ (X : TopCat.{0}) := (sheafForget X).obj (fieldConstantSheaf ℂ X)
private abbrev e₀ := ComplexShape.embeddingUpNat
private abbrev extStd (X : TopCat.{0}) : CochainComplex.Plus (A₀ X) :=
  ⟨((CochainComplex.single₀ (A₀ X)).obj (complexSupportConstant X)).extend e₀,⟨0,inferInstance⟩⟩
private abbrev cs₀ (X : TopCat.{0}) := singleZero (typ X)

/-- The degree-zero underlying linear constants read as the additive
constant complex used in the ordinary localization sequence. -/
def complexStandardSingleToAdditiveConstant (X : TopCat.{0}) :
    (Q₀ X).obj (cs₀ X) ≅ additiveConstantInDerived X :=
  let j := (CochainComplex.singleFunctor (A₀ X) 0).mapIso (additiveStandardComplexConstantIso X).symm
  (Q₀ X).mapIso
    ((CochainComplex.Plus.fullyFaithfulι (A₀ X)).preimageIso
      (j ≪≫ (extendSingleIso e₀ (complexSupportConstant X) 0 0 rfl).symm))

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]

private theorem standardCoefficientFactor :
    (complexStandardSingleToAdditiveConstant X).hom ≫ (complexConstantDerivedLocallyConstantIso X).hom =
      (DerivedCategory.Plus.singleFunctor (A₀ X) 0).map
        ((sheafForget X).map (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom) ≫
      (Q₀ X).map (extendedOneIso ((sheafForget X).obj (locallyConstantSheaf X))).inv := by
  let P := CochainComplex.Plus.ι (A₀ X)
  let Q := Q₀ X
  let L := complexSupportConstant X
  let v := complexSingularConstantIso X
  let w := (sheafForget X).mapIso (DeRhamResolution.constantComplexLocallyConstantIsoOn X)
  let c := additiveStandardComplexConstantIso X
  let a : cs₀ X ≅ extStd X := (CochainComplex.Plus.fullyFaithfulι (A₀ X)).preimageIso
    ((CochainComplex.singleFunctor (A₀ X) 0).mapIso c.symm ≪≫ (extendSingleIso e₀ L 0 0 rfl).symm)
  let b : extStd X ≅ complexLocallyConstantComplex X := (CochainComplex.Plus.fullyFaithfulι (A₀ X)).preimageIso
    ((e₀.extendFunctor (A₀ X)).mapIso ((CochainComplex.single₀ (A₀ X)).mapIso v))
  let f : cs₀ X ⟶ singleZero ((sheafForget X).obj (locallyConstantSheaf X)) :=
    ⟨(CochainComplex.singleFunctor (A₀ X) 0).map w.hom⟩
  let g := extendedOneIso ((sheafForget X).obj (locallyConstantSheaf X))
  change Q.map a.hom ≫ Q.map b.hom = Q.map f ≫ Q.map g.inv
  rw [← Q.map_comp,← Q.map_comp]
  apply congrArg Q.map
  apply P.map_injective
  let J := CochainComplex.singleFunctor (A₀ X) 0
  change (J.map c.inv ≫ (extendSingleIso e₀ L 0 0 rfl).inv) ≫
    extendMap ((CochainComplex.single₀ (A₀ X)).map v.hom) e₀ =
      J.map w.hom ≫ (extendSingleIso e₀ ((sheafForget X).obj (locallyConstantSheaf X)) 0 0 rfl).inv
  have hv : c.inv ≫ v.hom = w.hom := by
    change (w.hom ≫ v.inv) ≫ v.hom = w.hom
    rw [Category.assoc,v.inv_hom_id,Category.comp_id]
  rw [Category.assoc,← extend_single_inv_natural v.hom,← Category.assoc,← J.map_comp,hv]

private theorem absoluteConstantSquare {C : Type*} [Category C]
    {A B D E L F : C} (p : A ⟶ B) (m : B ⟶ D) (n : D ⟶ E) (b : E ≅ L)
    (u : D ⟶ F) (v : F ⟶ L) (s : B ⟶ L) (r : A ⟶ L)
    (hn : n ≫ b.hom = u ≫ v) (hs : m ≫ u ≫ v = s) (hr : p ≫ s = r) :
    p ≫ m ≫ n = r ≫ b.inv := by
  apply (cancel_mono b.hom).mp
  simp only [Category.assoc,b.inv_hom_id,Category.comp_id,hn,hs,hr]

/-- The additive standard absolute Betti readout agrees with the
ordinary locally constant one, with the usual top-open pullback. -/
theorem complexAbsoluteStandardFromNative_additiveConstant [MetrizableSpace X] (n : ℕ) :
    (complexAbsoluteStandardFromNative X n).hom ≫
      (R₀ X n).map (complexStandardSingleToAdditiveConstant X).hom ≫
      (H n).map ((τ X).hom.app (additiveConstantInDerived X)) =
    UC.map (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom n) ≫
      (complexBettiToLocallyConstant X n).hom ≫
      (R X n).map (complexConstantDerivedLocallyConstantIso X).inv := by
  let h := H n
  let φ := R₀ X n
  let ψ := R X n
  let a := complexStandardSingleToAdditiveConstant X
  let b := complexConstantDerivedLocallyConstantIso X
  let t := (τ X).hom
  let s := complexAbsoluteTargetIso X n
  have hn : h.map (t.app (additiveConstantInDerived X)) ≫ ψ.map b.hom =
      φ.map b.hom ≫ h.map (t.app ((Q₀ X).obj (complexLocallyConstantComplex X))) :=
    ((h.map_comp _ _).symm.trans (congrArg h.map (t.naturality b.hom).symm)).trans (h.map_comp _ _)
  have hs : φ.map a.hom ≫ φ.map b.hom ≫ h.map (t.app ((Q₀ X).obj (complexLocallyConstantComplex X))) = s.hom := by
    rw [← φ.map_comp_assoc,standardCoefficientFactor]
    simp only [s,complexAbsoluteTargetIso,additiveAbsoluteTargetIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
    exact (h.map_comp _ _).symm
  let p := (complexAbsoluteStandardFromNative X n).hom
  let r := UC.map (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom n) ≫
    (complexBettiToLocallyConstant X n).hom
  let v := h.map (t.app ((Q₀ X).obj (complexLocallyConstantComplex X)))
  have hr : p ≫ s.hom = r := complexAbsoluteStandard_eq X n
  exact (absoluteConstantSquare p (φ.map a.hom) (h.map (t.app (additiveConstantInDerived X)))
    (ψ.mapIso b) (φ.map b.hom) v s.hom r hn hs hr).trans (Category.assoc _ _ _)

#print axioms standardCoefficientFactor
#print axioms complexAbsoluteStandardFromNative_additiveConstant

end
end MumfordUpstream.ComplexAbsoluteInjectiveBetti
