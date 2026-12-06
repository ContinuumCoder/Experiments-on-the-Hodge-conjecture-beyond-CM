import MumfordUpstream.CubicRelativeCoordinateFrames
import MumfordUpstream.CubicProjectiveGlobalEuler
import MumfordUpstream.CubicProjectiveSimplePoleSections

/-! # The comparison map from the two relative cotangent terms -/

namespace MumfordUpstream.CubicProjectiveSimplePoleMorphisms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames CubicProjectiveSimplePoleOverlaps
open CubicProjectiveSimplePoleSections CubicProjectiveSimplePoleRelation CubicRelativeCoordinateFrames
open CubicRelativeEuler CubicRelativeTwistFrames CubicProjectiveTensorUnit
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

variable {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev X := relativeProjectiveFour R
private abbrev O := Line.Bundles.structureModule (relativeProjectiveFour R)
private abbrev P := (positiveBundle R).sheaf
private abbrev Q := twistedAbsoluteForms R 4

abbrev nestedTarget (R : Type) [CommRing R] [Algebra ℂ R] := (positiveBundle R).sheaf ⊗ twistedAbsoluteForms R 4

def localNestedVolume (i : Fin 5) (p : Forms (absoluteChartRing R i) 4) :
    Γ(nestedTarget R, homogeneousChart R i) :=
  TensorSections.tensorSection P Q (homogeneousChart R i) (coordinateFrameSection R i) (localTwistedVolume 4 i p)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
private theorem nestedVertical_compatible (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    (nestedTarget R).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
      (localNestedVolume i (verticalRawVolume (R := R) i)) =
    (nestedTarget R).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localNestedVolume k (verticalRawVolume (R := R) k)) := by
  let W := relativeOverlap R i k
  let A := overlapRing (R := R) i k
  let u := transition (R := R) i k
  let hi := coordinateOpenOverlap_le_left (R := R) i k
  let hk := coordinateOpenOverlap_le_right (R := R) i k
  let p := verticalRawVolume (R := R) i
  let q := verticalRawVolume (R := R) k
  let s : Γ(relativeProjectiveFour R, W) := (u ^ (-(5 : ℤ))).val
  let t : Γ(relativeProjectiveFour R, W) := (u ^ (4 : ℤ)).val
  let r : Γ(relativeProjectiveFour R, W) := u.val
  let ξi := coordinateFrameSection R i
  let ξk := coordinateFrameSection R k
  let v := (twistedAbsoluteForms R 4).presheaf.map (homOfLE hi).op (localTwistedVolume 4 i p)
  let ξ := ((positiveBundle R).sheaf).presheaf.map (homOfLE hi).op ξi
  have hpow : (show A from s) = (↑u⁻¹ : A) ^ 5 := by
    change (↑(u ^ (-(5 : ℤ))) : A) = _
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have hl : formsMap (restrictLeft (R := R) i k) 4 p = Mumford.ProjectiveTopVolume.coordinateTopForm ℂ (coordLeft (R := R) i k) i :=
    CubicProjectiveTopForms.formsMap_coordinateTopForm _ _ _
  have hr : formsMap (restrictRight (R := R) i k) 4 q = Mumford.ProjectiveTopVolume.coordinateTopForm ℂ (coordRight (R := R) i k) k :=
    CubicProjectiveTopForms.formsMap_coordinateTopForm _ _ _
  have hq : formsMap (restrictRight (R := R) i k) 4 q =
      (show A from s) • formsMap (restrictLeft (R := R) i k) 4 p :=
    hr.trans ((verticalVolume_transition F i k).trans
      ((congrArg (fun z : A => z • Mumford.ProjectiveTopVolume.coordinateTopForm ℂ (coordLeft (R := R) i k) i) hpow.symm).trans
        (congrArg ((show A from s) • ·) hl.symm)))
  have hv := localTwistedVolume_transition 4 i k p q s hq
  have hξ := coordinateFrameSection_transition R i k
  let vInv : Γ(relativeProjectiveFour R, W) := (u⁻¹).val
  have hs : s * t = vInv := by
    have h := (zpow_add u (-(5 : ℤ)) (4 : ℤ)).symm
    have h' : -(5 : ℤ) + 4 = -1 := by decide
    rw [h', zpow_neg_one] at h
    exact congrArg Units.val h
  have hunit : r * (s * t) = 1 := (congrArg (r * ·) hs).trans (Units.mul_inv u)
  let tensor := TensorSections.tensorSection (positiveBundle R).sheaf (twistedAbsoluteForms R 4) W
  symm
  calc
    _ = tensor (r • ξ) ((s * t) • v) :=
      (TensorSections.tensorSection_restrict (positiveBundle R).sheaf (twistedAbsoluteForms R 4) hk ξk
        (localTwistedVolume 4 k q)).trans (congrArg₂ tensor hξ hv)
    _ = (r * (s * t)) • tensor ξ v := TensorSectionBilinear.tensorSection_smul_both _ _ W _ _ _ _
    _ = tensor ξ v := (congrArg (fun z => z • tensor ξ v) hunit).trans (one_smul _ _)
    _ = _ := (TensorSections.tensorSection_restrict (positiveBundle R).sheaf (twistedAbsoluteForms R 4) hi ξi
      (localTwistedVolume 4 i p)).symm

private theorem nestedVertical_exists (F : AbsoluteCoordinateFrames R) :
    ∃ g : (O (R := R)) ⟶ nestedTarget R,
      ∀ i, g.app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
        localNestedVolume i (verticalRawVolume (R := R) i) :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := relativeProjectiveFour R)
    (nestedTarget R) (homogeneousChart R) (relativeChartCover R).exists_mem (relativeOverlap R)
    (coordinateOpenOverlap_le_left (R := R)) (coordinateOpenOverlap_le_right (R := R))
    (coordinateOpenOverlap_eq (R := R)) (fun i => localNestedVolume i (verticalRawVolume (R := R) i))
    (nestedVertical_compatible F)).exists

def nestedVertical (F : AbsoluteCoordinateFrames R) : O (R := R) ⟶ nestedTarget R := (nestedVertical_exists F).choose

theorem nestedVertical_app (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    (nestedVertical F).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      localNestedVolume i (verticalRawVolume (R := R) i) :=
  (nestedVertical_exists F).choose_spec i

def nestedHorizontal (F : AbsoluteCoordinateFrames R) (j : Fin 5) : (positiveBundle R).sheaf ⟶ nestedTarget R :=
  (tensorStructureUnitIso (positiveBundle R).sheaf).inv ≫ (𝟙 (positiveBundle R).sheaf ⊗ₘ globalHorizontalVolume F j)

theorem coordinate_comp_nestedHorizontal (F : AbsoluteCoordinateFrames R) (i j : Fin 5) :
    coordinateSection R i ≫ nestedHorizontal F j =
      (tensorStructureUnitIso (O (R := R))).inv ≫ (coordinateSection R i ⊗ₘ globalHorizontalVolume F j) :=
  CubicProjectiveGlobalEuler.tensorUnit_comp_column (coordinateSection R i) (globalHorizontalVolume F j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem nestedHorizontal_app (F : AbsoluteCoordinateFrames R) (i j : Fin 5) :
    (coordinateSection R i ≫ nestedHorizontal F j).app (homogeneousChart R i)
      (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) = localNestedVolume i (horizontalRawVolume F i j) := by
  let U := homogeneousChart R i
  let O := Line.Bundles.structureModule (relativeProjectiveFour R)
  let E := tensorStructureUnitIso O
  let e := TensorSections.tensorSection O O U (1 : Γ(relativeProjectiveFour R, U)) (1 : Γ(relativeProjectiveFour R, U))
  have hm : E.hom.val.app (op U) e = (1 : Γ(relativeProjectiveFour R, U)) :=
    tensorStructureUnitIso_pure_section O U (1 : Γ(relativeProjectiveFour R, U))
  have he : E.inv.val.app (op U) (1 : Γ(relativeProjectiveFour R, U)) = e :=
    (congrArg (E.inv.val.app (op U)) hm.symm).trans (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E.symm (op U) e)
  let g := coordinateSection R i ⊗ₘ globalHorizontalVolume F j
  have hg := congrArg (fun f => f.val.app (op U) (1 : Γ(relativeProjectiveFour R, U))) (coordinate_comp_nestedHorizontal F i j)
  have ht := TensorFrameSections.tensorSection_map (X := relativeProjectiveFour R)
    (coordinateSection R i) (globalHorizontalVolume F j) U (1 : Γ(relativeProjectiveFour R, U)) (1 : Γ(relativeProjectiveFour R, U))
  exact hg.trans ((congrArg (g.val.app (op U)) he).trans (ht.trans
    (congrArg₂ (TensorSections.tensorSection (positiveBundle R).sheaf (twistedAbsoluteForms R 4) U)
      (coordinateFrameSection_app R i) (globalHorizontalVolume_app F i j))))

abbrev twistedNestedTarget (R : Type) [CommRing R] [Algebra ℂ R] := (relativeNegativeTwist R).obj (nestedTarget R)

def simplePoleTargetIso (R : Type) [CommRing R] [Algebra ℂ R] :
    twistedNestedTarget R ≅ twistedAbsoluteForms R 3 := by
  let A := relativeTwist R (-2)
  let B := relativeTwist R (-1)
  let M := absoluteForms R
  let T := relativeTwist R 4
  exact (α_ A (positiveBundle R).sheaf (twistedAbsoluteForms R 4)).symm ≪≫
    (relativeEulerTargetIso R ⊗ᵢ Iso.refl (twistedAbsoluteForms R 4)) ≪≫
    (α_ B M T).symm ≪≫ (BraidedCategory.braiding B M ⊗ᵢ Iso.refl T) ≪≫ α_ M B T ≪≫
    (Iso.refl M ⊗ᵢ TwistShiftIso.MvPolynomial.coordinateHyperplaneIdealModulePowerTensorPoleSheafPowerIsoOfLE
      (R := R) (0 : Fin 5) 1 4 (by decide))

def verticalComparison (F : AbsoluteCoordinateFrames R) : relativeTwist R (-2) ⟶ twistedNestedTarget R :=
  (relativeEulerSourceIso R).inv ≫ (relativeNegativeTwist R).map (nestedVertical F)

def horizontalComparisonColumn (F : AbsoluteCoordinateFrames R) (j : Fin 5) : relativeTwist R (-1) ⟶ twistedNestedTarget R :=
  (relativeEulerTargetIso R).inv ≫ (relativeNegativeTwist R).map (nestedHorizontal F j)

def horizontalMiddleComparison (F : AbsoluteCoordinateFrames R) : (⨁ relativeEulerSummands R) ⟶ twistedNestedTarget R :=
  biproduct.desc (horizontalComparisonColumn F)

private theorem horizontalComparisonColumn_comp (F : AbsoluteCoordinateFrames R) (j : Fin 5) :
    relativeEulerComponent R j ≫ horizontalComparisonColumn F j =
      ((relativeEulerSourceIso R).inv ≫ (relativeNegativeTwist R).map (tensorStructureUnitIso (O (R := R))).inv) ≫
        (relativeNegativeTwist R).map (coordinateSection R j ⊗ₘ globalHorizontalVolume F j) := by
  let T := relativeNegativeTwist R
  let E := relativeEulerSourceIso R
  let D := relativeEulerTargetIso R
  let s : O (R := R) ⟶ (positiveBundle R).sheaf := coordinateSection R j
  let g := nestedHorizontal F j
  calc
    _ = E.inv ≫ T.map (s ≫ g) := by
      change (E.inv ≫ T.map s ≫ D.hom) ≫ (D.inv ≫ T.map g) = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc, T.map_comp]
    _ = _ := (congrArg (fun f => E.inv ≫ T.map f) (coordinate_comp_nestedHorizontal F j j)).trans
      ((congrArg (E.inv ≫ ·) (T.map_comp _ _)).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
theorem horizontalMiddleComparison_comp (F : AbsoluteCoordinateFrames R) :
    relativeEulerMap R ≫ horizontalMiddleComparison F = 0 := by
  let T := relativeNegativeTwist R
  let : T.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
    exact Functor.additive_of_preservesBinaryBiproducts T
  let a := (relativeEulerSourceIso R).inv ≫ T.map (tensorStructureUnitIso (O (R := R))).inv
  let h (j : Fin 5) := coordinateSection R j ⊗ₘ globalHorizontalVolume F j
  have hsum : T.map (horizontalRelation F) = ∑ j : Fin 5, T.map (h j) := T.map_sum h Finset.univ
  have h₁ : relativeEulerMap R ≫ horizontalMiddleComparison F =
      (∑ j : Fin 5, relativeEulerComponent R j ≫ horizontalComparisonColumn F j) := biproduct.lift_desc
  have h₂ : (∑ j : Fin 5, relativeEulerComponent R j ≫ horizontalComparisonColumn F j) =
      (∑ j : Fin 5, a ≫ T.map (h j)) :=
    Finset.sum_congr rfl (fun j _ => horizontalComparisonColumn_comp F j)
  have h₃ : (∑ j : Fin 5, a ≫ T.map (h j)) = a ≫ T.map (horizontalRelation F) :=
    (Preadditive.comp_sum Finset.univ a (fun j => T.map (h j))).symm.trans (congrArg (a ≫ ·) hsum.symm)
  have h₄ : a ≫ T.map (horizontalRelation F) = 0 :=
    (congrArg (fun g => a ≫ T.map g) (horizontalRelation_zero F)).trans
      ((congrArg (a ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

def relativeSimplePoleComparison (F : AbsoluteCoordinateFrames R) :
    relativeTwist R (-2) ⊞ relativeEulerCokernel R ⟶ twistedAbsoluteForms R 3 :=
  biprod.desc (verticalComparison F)
    (cokernel.desc (relativeEulerMap R) (horizontalMiddleComparison F) (horizontalMiddleComparison_comp F)) ≫
      (simplePoleTargetIso R).hom

abbrev comparisonToNestedTarget (F : AbsoluteCoordinateFrames R) :
    relativeTwist R (-2) ⊞ relativeEulerCokernel R ⟶ twistedNestedTarget R :=
  biprod.desc (verticalComparison F)
    (cokernel.desc (relativeEulerMap R) (horizontalMiddleComparison F) (horizontalMiddleComparison_comp F))

#print axioms nestedVertical_app
#print axioms nestedHorizontal_app
#print axioms relativeSimplePoleComparison

end

end MumfordUpstream.CubicProjectiveSimplePoleMorphisms
