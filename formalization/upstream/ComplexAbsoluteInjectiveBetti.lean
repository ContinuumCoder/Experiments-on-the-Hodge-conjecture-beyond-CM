import MumfordUpstream.ComplexSingularSupportDerived
import MumfordUpstream.LocallyConstantBettiCoefficient

/-! The absolute Betti comparison uses the augmentation of the actual
additive injective resolution chosen for ordinary localization. -/

namespace MumfordUpstream.ComplexAbsoluteInjectiveBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev e := ComplexShape.embeddingUpNat
local instance complexAbsInjDerivedA (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance complexAbsInjDerivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance complexAbsInjΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev B (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev D (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℂ)
private abbrev J (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨((CochainComplex.single₀ (A X)).obj (D X)).extend e,⟨0,inferInstance⟩⟩
private abbrev I (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X,⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev K (X : TopCat.{0}) := absoluteAdditiveSingularComplex X ℂ
private abbrev L (X : TopCat.{0}) := complexLocallyConstantComplex X
private abbrev a (X : TopCat.{0}) : J X ⟶ I X := ⟨constantAugmentation X⟩

private def constantComplexLocallyConstantPlus (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] : J X ≅ L X :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    ((e.extendFunctor (A X)).mapIso ((CochainComplex.single₀ (A X)).mapIso (complexSingularConstantIso X)))

private theorem constantComplexLocallyConstantPlus_comparison (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    (constantComplexLocallyConstantPlus X).hom ≫ absoluteComplexAugmentation X ≫
      (show K X ⟶ I X from ⟨complexSingularToInjective X⟩) = a X := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let c := ((CochainComplex.single₀ (A X)).mapIso (complexSingularConstantIso X)).hom
  let d := (constantComplexLocallyConstantPlus X).hom
  let b := (absoluteComplexAugmentation X).hom
  let F := CochainComplex.Plus.ι (A X)
  let m : F.obj (J X) ⟶ F.obj (L X) :=
    ((e.extendFunctor (A X)).mapIso ((CochainComplex.single₀ (A X)).mapIso (complexSingularConstantIso X))).hom
  have hd : d.hom = extendMap c e := (CochainComplex.Plus.fullyFaithfulι (A X)).map_preimage m
  change d.hom ≫ b ≫ complexSingularToInjective X = constantAugmentation X
  rw [hd,← Category.assoc]
  change (extendMap c e ≫ extendMap _ e) ≫ complexSingularToInjective X = _
  rw [← extendMap_comp]
  exact complexSingularToInjective_augments X

/-- The single additive constant object of localization in the
locally constant convention. -/
def complexConstantDerivedLocallyConstantIso (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    additiveConstantInDerived X ≅ (Q X).obj (L X) :=
  (Q X).mapIso (constantComplexLocallyConstantPlus X)

/-- The actual augmented injective comparison on the open and the
absolute Betti comparison both read the same singular cochains. -/
theorem complexLocallyConstantBetti_injective (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) :
    (complexBettiToLocallyConstant X n).hom ≫ (B X n).map (complexConstantDerivedLocallyConstantIso X).inv ≫
      (B X n).map ((Q X).map (a X)) =
    (complexBettiToAdditiveSingular X n).hom ≫
      (B X n).map ((Q X).map (show K X ⟶ I X from ⟨complexSingularToInjective X⟩)) := by
  let G := B X n
  let z := complexConstantDerivedLocallyConstantIso X
  let u := absoluteComplexAugmentation X
  let j : K X ⟶ I X := ⟨complexSingularToInjective X⟩
  let w := @asIso _ _ _ _ ((Q X).map u)
    (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) u (absoluteComplexAugmentation_quasiIso X))
  have h : (Q X).map (a X) = z.hom ≫ w.hom ≫ (Q X).map j := by
    have h₀ := constantComplexLocallyConstantPlus_comparison X
    rw [← h₀,(Q X).map_comp,(Q X).map_comp]
    rfl
  change (complexBettiToAdditiveSingular X n).hom ≫ G.map w.inv ≫ G.map z.inv ≫
      G.map ((Q X).map (a X)) =
    (complexBettiToAdditiveSingular X n).hom ≫ G.map ((Q X).map j)
  have hz : G.map z.inv ≫ G.map ((Q X).map (a X)) = G.map w.hom ≫ G.map ((Q X).map j) := by
    rw [h,← G.map_comp,z.inv_hom_id_assoc,G.map_comp]
  rw [hz]
  exact congrArg ((complexBettiToAdditiveSingular X n).hom ≫ ·) ((G.mapIso w).inv_hom_id_assoc _)

#print axioms complexLocallyConstantBetti_injective

end
end MumfordUpstream.ComplexAbsoluteInjectiveBetti
