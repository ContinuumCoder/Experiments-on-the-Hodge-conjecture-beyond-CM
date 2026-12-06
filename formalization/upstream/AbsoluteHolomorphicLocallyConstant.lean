import MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
import MumfordUpstream.ComplexAbsoluteStandardLocallyConstant
import MumfordUpstream.ComplexConstantBettiNaturality

/-! In the positive additive model used on the actual scheme complement,
the absolute Betti inverse reads through the locally constant object. -/

namespace MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.AbsoluteLocallyConstantModel
open MumfordUpstream.AbsoluteFromNativeStandardTarget MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ComplexAbsoluteInjectiveBetti MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive

private abbrev Q₀ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor B (n : ℤ)
private abbrev R (X : TopCat.{0}) (n : ℕ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev R₀ (X : TopCat.{0}) (n : ℕ) := (Γ₀ X).rightDerivedFunctorPlus ⋙ H n

/-- The scheme cochain convention and the localization constant object
are identified by the actual common degree-zero additive constants. -/
def absolutePositiveToAdditiveConstantIso (X : TopCat.{0}) :
    (Q₀ X).obj (positiveComplex ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X))) ≅
      additiveConstantInDerived X :=
  (Q₀ X).mapIso (absoluteStandardAdditiveCoefficients X) ≪≫ complexStandardSingleToAdditiveConstant X

private theorem extendSingleIso_change_embedding {C : Type*} [Category C] [Abelian C]
    {e e' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)} (h : e = e')
    (V : C) (he : e.f 0 = 0) (he' : e'.f 0 = 0) :
    (extendSingleIso e V 0 0 he).hom ≫ (extendSingleIso e' V 0 0 he').inv =
      (eqToIso (congrArg (((CochainComplex.single₀ C).obj V).extend ·) h)).hom := by
  subst e'
  exact (extendSingleIso e V 0 0 he).hom_inv_id

theorem absolutePositiveToAdditiveConstantIso_eq (X : TopCat.{0}) :
    absolutePositiveToAdditiveConstantIso X = constantEmbeddingChange X := by
  apply Iso.ext
  let p := absoluteStandardAdditiveCoefficients X
  let c := additiveStandardComplexConstantIso X
  let V := complexSupportConstant X
  let e := ComplexShape.embeddingUpIntGE 0
  let e' := ComplexShape.embeddingUpNat
  let a := CochainComplex.singleFunctor (A X) 0
  let j := (CochainComplex.single₀ (A X)).obj V
  let b : CochainComplex.Plus (A X) := ⟨j.extend e',⟨0,inferInstance⟩⟩
  let q := Q₀ X
  let k : positiveComplex j ≅ b := (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (eqToIso (congrArg (j.extend ·) embeddingUpIntGE_zero_eq_nat))
  let w : singleZero ((sheafForget X).obj (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexSheafOn X)) ≅ b :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      (a.mapIso c.symm ≪≫ (extendSingleIso e' V 0 0 rfl).symm)
  change q.map p.hom ≫ q.map w.hom = q.map k.hom
  rw [← q.map_comp]
  apply congrArg q.map
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let i := extendSingleIso e V 0 0 rfl
  let i' := extendSingleIso e' V 0 0 rfl
  let u := a.mapIso c
  change (i.hom ≫ u.hom) ≫ u.inv ≫ i'.inv =
    (eqToIso (congrArg (j.extend ·) embeddingUpIntGE_zero_eq_nat)).hom
  rw [Category.assoc,u.hom_inv_id_assoc]
  exact extendSingleIso_change_embedding embeddingUpIntGE_zero_eq_nat V rfl rfl

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

/-- The positive-cochain absolute normalization is exactly the Betti
readout used in the additive ordinary localization sequence. -/
theorem absoluteStandardComplexBettiIso_inv_locallyConstant (n : ℕ) :
    (absoluteStandardComplexBettiIso X n).inv ≫
      (R₀ X n).map (absolutePositiveToAdditiveConstantIso X).hom ≫
      (H n).map ((rightDerivedNatIso (globalSectionsTopIso X)).hom.app (additiveConstantInDerived X)) =
    UC.map (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom n) ≫
      (complexBettiToLocallyConstant X n).hom ≫
      (R X n).map (complexConstantDerivedLocallyConstantIso X).inv := by
  let p := (R₀ X n).mapIso ((Q₀ X).mapIso (absoluteStandardAdditiveCoefficients X))
  let q := (R₀ X n).map (complexStandardSingleToAdditiveConstant X).hom
  let r := (H n).map ((rightDerivedNatIso (globalSectionsTopIso X)).hom.app (additiveConstantInDerived X))
  let s := (complexAbsoluteStandardFromNative X n).hom
  change (s ≫ p.inv) ≫ (R₀ X n).map
    (((Q₀ X).mapIso (absoluteStandardAdditiveCoefficients X)).hom ≫
      (complexStandardSingleToAdditiveConstant X).hom) ≫ r = _
  rw [(R₀ X n).map_comp]
  change (s ≫ p.inv) ≫ (p.hom ≫ q) ≫ r = _
  simp only [Category.assoc,p.inv_hom_id_assoc]
  exact complexAbsoluteStandardFromNative_additiveConstant X n

#print axioms absoluteStandardComplexBettiIso_inv_locallyConstant

private theorem from_comparison_inverse {C : Type*} [Category C]
    {A B D : C} (t : A ≅ B) (p : D ≅ B) (s : A ≅ D) (h : s.inv ≫ t.hom = p.hom) :
    s.hom = t.hom ≫ p.inv := by
  apply (cancel_epi s.inv).mp
  rw [s.inv_hom_id,← Category.assoc,h,p.hom_inv_id]

/-- The native absolute Betti normalization equals the inverse of the
positive constant Betti readout after changing the sections functor. -/
theorem absoluteStandardComplexBettiIso_hom_positiveConstant (n : ℕ) :
    (absoluteStandardComplexBettiIso X n).hom =
    (H n).map ((rightDerivedNatIso (globalSectionsTopIso X)).hom.app
      ((Q₀ X).obj (positiveComplex ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X))))) ≫
      (complexBettiToPositiveConstant X n).inv := by
  let κ := constantEmbeddingChange X
  let Γ₀d := (Γ₀ X).rightDerivedFunctorPlus
  let Γd := (Γ X).rightDerivedFunctorPlus
  let t := (rightDerivedNatIso (globalSectionsTopIso X)).hom
  let s := absoluteStandardComplexBettiIso X n
  let o := complexBettiToPositiveConstant X n
  let p := (R X n).mapIso κ
  let q := (R₀ X n).mapIso κ
  let h := H n
  let τ := h.mapIso ((rightDerivedNatIso (globalSectionsTopIso X)).app
    ((Q₀ X).obj (positiveComplex ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)))))
  have hNat : q.hom ≫ h.map (t.app (additiveConstantInDerived X)) = τ.hom ≫ p.hom := by
    change h.map (Γ₀d.map κ.hom) ≫ h.map (t.app (additiveConstantInDerived X)) =
      h.map (t.app _) ≫ h.map (Γd.map κ.hom)
    exact ((h.map_comp _ _).symm.trans (congrArg h.map (t.naturality κ.hom))).trans (h.map_comp _ _)
  have hs := absoluteStandardComplexBettiIso_inv_locallyConstant X n
  rw [absolutePositiveToAdditiveConstantIso_eq] at hs
  have h₁ : s.inv ≫ τ.hom ≫ p.hom = o.hom ≫ p.hom := by
    have h₂ : o.hom ≫ p.hom =
      UC.map (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso X).hom n) ≫
        (complexBettiToLocallyConstant X n).hom ≫ (R X n).map (complexConstantDerivedLocallyConstantIso X).inv := by
      unfold o complexBettiToPositiveConstant
      simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.mapIso_inv,Category.assoc]
      change _ ≫ _ ≫ _ ≫ p.inv ≫ p.hom = _
      rw [p.inv_hom_id,Category.comp_id]
      rfl
    rw [← hNat,h₂]
    exact hs
  have h₃ : s.inv ≫ τ.hom = o.hom := (cancel_mono p.hom).mp ((Category.assoc _ _ _).trans h₁)
  exact from_comparison_inverse τ o s h₃

#print axioms absolutePositiveToAdditiveConstantIso_eq
#print axioms absoluteStandardComplexBettiIso_hom_positiveConstant

end
end MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
