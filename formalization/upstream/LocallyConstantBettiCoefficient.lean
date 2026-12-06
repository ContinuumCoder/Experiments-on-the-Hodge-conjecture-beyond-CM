import MumfordUpstream.LocallyConstantCoefficientAugmentation

/-! The actual ordinary Betti inclusion is the derived map of
locally constant coefficients. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
local instance locallyConstantAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance locallyConstantSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance locallyConstantGlobalSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

private def qAug :=
  let f := absoluteRationalAugmentation X
  @asIso _ _ _ _ ((Q X).map f) (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) f
    (absoluteRationalAugmentation_quasiIso X))

private def cAug :=
  let f := absoluteComplexAugmentation X
  @asIso _ _ _ _ ((Q X).map f) (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) f
    (absoluteComplexAugmentation_quasiIso X))

def rationalBettiToLocallyConstant (n : ℕ) :=
  rationalBettiToAdditiveSingular X n ≪≫ (H X n).mapIso (qAug X).symm

def complexBettiToLocallyConstant (n : ℕ) :=
  complexBettiToAdditiveSingular X n ≪≫ (H X n).mapIso (cAug X).symm

private theorem augmentation_cancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B L : C} (e : A ≅ B) (f : B ⟶ L) (g : A ⟶ L) (h : e.hom ≫ f = g) :
    F.map e.inv ≫ F.map g = F.map f := by
  rw [← F.map_comp,← h,e.inv_hom_id_assoc]

theorem rationalBettiToLocallyConstant_lift (n : ℕ) {J : CochainComplex.Plus (A X)}
    (f : absoluteAdditiveSingularComplex X ℚ ⟶ J) (a : rationalLocallyConstantComplex X ⟶ J)
    (h : absoluteRationalAugmentation X ≫ f = a) :
    (rationalBettiToLocallyConstant X n).hom ≫ (H X n).map ((Q X).map a) =
      (rationalBettiToAdditiveSingular X n).hom ≫ (H X n).map ((Q X).map f) := by
  let p := qAug X
  let q := Q X
  have hp : p.hom ≫ q.map f = q.map a :=
    (q.map_comp (absoluteRationalAugmentation X) f).symm.trans (congrArg q.map h)
  change ((rationalBettiToAdditiveSingular X n).hom ≫ (H X n).map p.inv) ≫ _ = _
  exact (Category.assoc _ _ _).trans
    (congrArg ((rationalBettiToAdditiveSingular X n).hom ≫ ·) (augmentation_cancel (H X n) p _ _ hp))

theorem complexBettiToLocallyConstant_lift (n : ℕ) {J : CochainComplex.Plus (A X)}
    (f : absoluteAdditiveSingularComplex X ℂ ⟶ J) (a : complexLocallyConstantComplex X ⟶ J)
    (h : absoluteComplexAugmentation X ≫ f = a) :
    (complexBettiToLocallyConstant X n).hom ≫ (H X n).map ((Q X).map a) =
      (complexBettiToAdditiveSingular X n).hom ≫ (H X n).map ((Q X).map f) := by
  let p := cAug X
  let q := Q X
  have hp : p.hom ≫ q.map f = q.map a :=
    (q.map_comp (absoluteComplexAugmentation X) f).symm.trans (congrArg q.map h)
  change ((complexBettiToAdditiveSingular X n).hom ≫ (H X n).map p.inv) ≫ _ = _
  exact (Category.assoc _ _ _).trans
    (congrArg ((complexBettiToAdditiveSingular X n).hom ≫ ·) (augmentation_cancel (H X n) p _ _ hp))

#print axioms rationalBettiToLocallyConstant_lift
#print axioms complexBettiToLocallyConstant_lift

theorem locallyConstantBetti_coefficient (n : ℕ) :
    (rationalBettiToLocallyConstant X n).hom ≫ (H X n).map ((Q X).map (absoluteLocallyConstantCoefficient X)) =
      (forget₂ (ModuleCat.{0} ℚ) Ab).map (rationalToComplexCohomology (TopCat.of (⊤ : Opens X)) n) ≫
        (complexBettiToLocallyConstant X n).hom := by
  let p := (H X n).mapIso (qAug X)
  let q := (H X n).mapIso (cAug X)
  let a := (rationalBettiToAdditiveSingular X n).hom
  let b := (complexBettiToAdditiveSingular X n).hom
  let f := (H X n).map ((Q X).map (absoluteLocallyConstantCoefficient X))
  let g := (H X n).map ((Q X).map (absoluteAdditiveSingularCoefficient X))
  have h : p.hom ≫ g = f ≫ q.hom := by
    change (H X n).map ((Q X).map (absoluteRationalAugmentation X)) ≫
        (H X n).map ((Q X).map (absoluteAdditiveSingularCoefficient X)) =
      (H X n).map ((Q X).map (absoluteLocallyConstantCoefficient X)) ≫
        (H X n).map ((Q X).map (absoluteComplexAugmentation X))
    rw [← (H X n).map_comp,← (H X n).map_comp,← (Q X).map_comp,← (Q X).map_comp]
    exact congrArg (fun u => (H X n).map ((Q X).map u)) (absoluteLocallyConstantCoefficient_augmentation X)
  have h' : p.inv ≫ f = g ≫ q.inv := by
    apply (cancel_mono q.hom).mp
    rw [Category.assoc,← h,p.inv_hom_id_assoc,Category.assoc,q.inv_hom_id,Category.comp_id]
  change (a ≫ p.inv) ≫ f = _ ≫ b ≫ q.inv
  rw [Category.assoc,h',← Category.assoc,absoluteBettiToAdditiveSingular_coefficient X n,Category.assoc]

#print axioms locallyConstantBetti_coefficient

theorem locallyConstantBetti_scalar (n : ℕ) (a : ℂ) :
    (complexBettiToLocallyConstant X n).hom ≫
      (H X n).map ((Q X).map (absoluteLocallyConstantComplexScalar X a)) =
    (forget₂ (ModuleCat.{0} ℂ) Ab).map (a • 𝟙 _) ≫ (complexBettiToLocallyConstant X n).hom := by
  let p := (H X n).mapIso (cAug X)
  let b := (complexBettiToAdditiveSingular X n).hom
  let f := (H X n).map ((Q X).map (absoluteLocallyConstantComplexScalar X a))
  let g := (H X n).map ((Q X).map (absoluteAdditiveSingularScalar X a))
  have h : p.hom ≫ g = f ≫ p.hom := by
    change (H X n).map ((Q X).map (absoluteComplexAugmentation X)) ≫
        (H X n).map ((Q X).map (absoluteAdditiveSingularScalar X a)) =
      (H X n).map ((Q X).map (absoluteLocallyConstantComplexScalar X a)) ≫
        (H X n).map ((Q X).map (absoluteComplexAugmentation X))
    rw [← (H X n).map_comp,← (H X n).map_comp,← (Q X).map_comp,← (Q X).map_comp]
    exact congrArg (fun u => (H X n).map ((Q X).map u)) (absoluteLocallyConstantComplexScalar_augmentation X a)
  have h' : p.inv ≫ f = g ≫ p.inv := by
    apply (cancel_mono p.hom).mp
    rw [Category.assoc,← h,p.inv_hom_id_assoc,Category.assoc,p.inv_hom_id,Category.comp_id]
  change (b ≫ p.inv) ≫ f = _ ≫ b ≫ p.inv
  rw [Category.assoc,h',← Category.assoc,absoluteBettiToAdditiveSingular_scalar X n a,Category.assoc]

#print axioms locallyConstantBetti_scalar

end
end MumfordUpstream
