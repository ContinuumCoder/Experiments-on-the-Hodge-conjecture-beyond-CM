import MumfordUpstream.CubicProjectiveEulerComparison
import MumfordUpstream.CubicProjectiveGlobalContractions

/-! # The global comparison map from the projective Euler cokernel -/

namespace MumfordUpstream.CubicProjectiveGlobalEuler

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CubicProjectiveKoszul CubicProjectiveVanishing CubicProjectiveForms CubicProjectiveEuler
open CubicProjectiveEulerComparison CubicProjectiveGlobalContractions CubicProjectiveTensorUnit
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

private abbrev Q := projectiveThreeFormsQuarticTwist
private abbrev P := positiveBundle.sheaf
private abbrev O := Line.Bundles.structureModule projectiveFourSpace
private abbrev A := projectiveFourSpaceTwist (-2)
private abbrev B := projectiveFourSpaceTwist (-1)
private abbrev M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3
private abbrev T := projectiveFourSpaceTwist 4

def globalEulerTarget := twist.obj (P ⊗ Q)

def globalEulerTargetIso : globalEulerTarget ≅ nativeThreeFormsTwisted :=
  (α_ A P Q).symm ≪≫ (targetIso ⊗ᵢ Iso.refl Q) ≪≫
    (α_ B M T).symm ≪≫ (BraidedCategory.braiding B M ⊗ᵢ Iso.refl T) ≪≫
    α_ M B T ≪≫
    (Iso.refl M ⊗ᵢ TwistShiftIso.MvPolynomial.coordinateHyperplaneIdealModulePowerTensorPoleSheafPowerIsoOfLE
      (R := ℂ) (0 : Fin 5) 1 4 (by decide)) ≪≫
    TensorSections.monoidalTensorObjIso M (projectiveFourSpaceTwist 3)

private def rawColumn (j : Fin 5) : P ⟶ P ⊗ Q :=
  (tensorStructureUnitIso P).inv ≫ (𝟙 P ⊗ₘ globalContractionColumn j)

def globalEulerColumn (j : Fin 5) : B ⟶ globalEulerTarget :=
  targetIso.inv ≫ twist.map (rawColumn j)

def globalEulerMiddleMap : (⨁ eulerSummands) ⟶ globalEulerTarget :=
  biproduct.desc globalEulerColumn

theorem tensorUnit_comp_column {X : Scheme.{0}} {U V : X.Modules}
    (s : Invertible.Scheme.Modules.unitObj X ⟶ U) (v : Invertible.Scheme.Modules.unitObj X ⟶ V) :
    s ≫ ((tensorStructureUnitIso U).inv ≫ (𝟙 U ⊗ₘ v)) =
      (tensorStructureUnitIso (Invertible.Scheme.Modules.unitObj X)).inv ≫ (s ⊗ₘ v) := by
  calc
    _ = (s ≫ (tensorStructureUnitIso U).inv) ≫ (𝟙 U ⊗ₘ v) := (Category.assoc _ _ _).symm
    _ = ((tensorStructureUnitIso _).inv ≫ (s ⊗ₘ 𝟙 _)) ≫ (𝟙 U ⊗ₘ v) :=
      congrArg (· ≫ (𝟙 U ⊗ₘ v)) (tensorStructureUnitIso_inv_natural s)
    _ = _ := by rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

private theorem rawColumn_coordinate (j : Fin 5) :
    coordinateSection j ≫ rawColumn j =
      (tensorStructureUnitIso O).inv ≫ (coordinateSection j ⊗ₘ globalContractionColumn j) :=
  tensorUnit_comp_column (coordinateSection j) (globalContractionColumn j)

private theorem compose_after_cancellation {C : Type*} [Category C] (F : C ⥤ C)
    {X Y Z X' Y' : C} (e : F.obj X ≅ X') (u : F.obj Y ≅ Y')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (e.inv ≫ F.map f ≫ u.hom) ≫ (u.inv ≫ F.map g) = e.inv ≫ F.map (f ≫ g) := by
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, F.map_comp]

private theorem globalEulerColumn_comp (j : Fin 5) :
    eulerComponent j ≫ globalEulerColumn j =
      (sourceIso.inv ≫ twist.map (tensorStructureUnitIso O).inv) ≫
        twist.map (coordinateSection j ⊗ₘ globalContractionColumn j) := by
  calc
    _ = sourceIso.inv ≫ twist.map (coordinateSection j ≫ rawColumn j) :=
      compose_after_cancellation twist sourceIso targetIso (coordinateSection j) (rawColumn j)
    _ = _ := (congrArg (fun f => sourceIso.inv ≫ twist.map f) (rawColumn_coordinate j)).trans
      ((congrArg (sourceIso.inv ≫ ·) (twist.map_comp _ _)).trans (Category.assoc _ _ _).symm)

theorem globalEulerMiddleMap_condition : twistedEulerMap ≫ globalEulerMiddleMap = 0 := by
  let : twist.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts twist
    exact Functor.additive_of_preservesBinaryBiproducts twist
  let a := sourceIso.inv ≫ twist.map (tensorStructureUnitIso O).inv
  let h (j : Fin 5) := coordinateSection j ⊗ₘ globalContractionColumn j
  have hsum : twist.map globalEulerRelationMap = ∑ j : Fin 5, twist.map (h j) :=
    twist.map_sum h Finset.univ
  have h₁ : twistedEulerMap ≫ globalEulerMiddleMap =
      (∑ j : Fin 5, eulerComponent j ≫ globalEulerColumn j) :=
    biproduct.lift_desc (g := eulerComponent) (h := globalEulerColumn)
  have h₂ : (∑ j : Fin 5, eulerComponent j ≫ globalEulerColumn j) =
      (∑ j : Fin 5, a ≫ twist.map (h j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact globalEulerColumn_comp j
  have h₃ : (∑ j : Fin 5, a ≫ twist.map (h j)) = a ≫ twist.map globalEulerRelationMap :=
    (Preadditive.comp_sum Finset.univ a (fun j => twist.map (h j))).symm.trans
      (congrArg (a ≫ ·) hsum.symm)
  have h₄ : a ≫ twist.map globalEulerRelationMap = 0 :=
    (congrArg (fun g => a ≫ twist.map g) globalEulerRelationMap_zero).trans
      ((congrArg (a ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The projectively glued contractions factor through the actual Euler
cokernel and give a map to the sheaf of twisted three-forms. -/
def globalEulerComparison : twistedEulerCokernel ⟶ nativeThreeFormsTwisted :=
  cokernel.desc twistedEulerMap globalEulerMiddleMap globalEulerMiddleMap_condition ≫ globalEulerTargetIso.hom

#print axioms globalEulerTargetIso
#print axioms globalEulerMiddleMap_condition
#print axioms globalEulerComparison

end

end MumfordUpstream.CubicProjectiveGlobalEuler
