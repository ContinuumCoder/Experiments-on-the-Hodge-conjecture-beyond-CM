import MumfordUpstream.CubicProjectiveTwistedContractionSections
import MumfordUpstream.CubicProjectiveTensorSectionLinear
import MumfordUpstream.CubicProjectiveEulerComponents
import MumfordUpstream.CubicProjectiveFreeSections

/-! # Global projective volume contractions -/

namespace MumfordUpstream.CubicProjectiveGlobalContractions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveKoszul CubicProjectiveForms CubicProjectiveOverlap
open CubicProjectiveVanishing CubicProjectiveAmbientCharts CubicProjectiveTwistedContractionSections
open CubicProjectiveExteriorSections CubicProjectiveTwistFrames CubicProjectiveTensorSectionLinear
open CubicProjectiveEulerComponents CubicProjectiveFreeSections
open Mumford.ProjectiveExteriorContraction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

abbrev projectiveThreeFormsQuarticTwist : projectiveFourSpace.Modules :=
  (Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3) ⊗ projectiveFourSpaceTwist 4

private def columnVector (i j : Fin 5) : Fin 5 → ambientChartAlgebra i := Pi.single j 1

def localContractionColumn (i j : Fin 5) : Γ(projectiveThreeFormsQuarticTwist, chart i) :=
  localContractionWithTwist 4 i (columnVector i j)

private theorem map_columnVector {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (j : Fin 5) :
    f ∘ (Pi.single j 1 : Fin 5 → A) = (Pi.single j 1 : Fin 5 → B) := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

set_option backward.isDefEq.respectTransparency false in
theorem localContractionColumn_compatible (i k j : Fin 5) :
    projectiveThreeFormsQuarticTwist.presheaf.map
      (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op (localContractionColumn i j) =
    projectiveThreeFormsQuarticTwist.presheaf.map
      (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op (localContractionColumn k j) := by
  apply Eq.symm
  apply localContractionWithTwist_overlap
  let A := overlapAlgebra i k
  let u := transitionUnit i k
  let v : Fin 5 → A := Pi.single j 1
  have hl : leftRestriction i k ∘ columnVector i j = v :=
    map_columnVector (leftRestriction i k).hom.toRingHom j
  have hk : rightRestriction i k ∘ columnVector k j = v :=
    map_columnVector (rightRestriction i k).hom.toRingHom j
  rw [hl, hk]
  have hv : (u : A) • ((↑u⁻¹ : A) • v) + (0 : A) • rightCoordinate i k = v := by
    rw [smul_smul, Units.mul_inv, one_smul, zero_smul, add_zero]
  have h := overlap_contraction_transition i k ((↑u⁻¹ : A) • v) 0
  rw [hv, coordinateContraction_smul, smul_smul] at h
  have hs : (↑(u ^ (-(4 : ℤ))) : A) = (↑u⁻¹ : A) ^ 3 * (↑u⁻¹ : A) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_succ]
  rw [hs]
  exact h

/-- Each homogeneous coordinate vector contracts to a global section of
`Ω³(4)`, with the explicit coefficients on every standard chart. -/
theorem globalContractionColumn_exists (j : Fin 5) :
    ∃ g : Line.Bundles.structureModule projectiveFourSpace ⟶ projectiveThreeFormsQuarticTwist,
      ∀ i, g.app (chart i) (1 : Γ(projectiveFourSpace, chart i)) = localContractionColumn i j := by
  exact (SectionOverlap.Construction.SectionOverlapGluing.glue (X := projectiveFourSpace)
    projectiveThreeFormsQuarticTwist chart chartCover.exists_mem
    overlap (coordinateOpenOverlap_le_left (R := ℂ)) (coordinateOpenOverlap_le_right (R := ℂ))
    (coordinateOpenOverlap_eq (R := ℂ)) (fun i => localContractionColumn i j)
    (fun i k => localContractionColumn_compatible i k j)).exists

def globalContractionColumn (j : Fin 5) :
    Line.Bundles.structureModule projectiveFourSpace ⟶ projectiveThreeFormsQuarticTwist :=
  (globalContractionColumn_exists j).choose

theorem globalContractionColumn_app (i j : Fin 5) :
    (globalContractionColumn j).app (chart i) (1 : Γ(projectiveFourSpace, chart i)) =
      localContractionColumn i j :=
  (globalContractionColumn_exists j).choose_spec i

set_option backward.isDefEq.respectTransparency false in
/-- In the (i)th standard frame the five global columns satisfy the
Euler relation with coefficients (X_j/X_i). -/
theorem localContractionColumn_euler_relation (i : Fin 5) :
    (∑ j : Fin 5, (show Γ(projectiveFourSpace, chart i) from ambientCoordinate i j) •
      (localContractionColumn i j : Γ(projectiveThreeFormsQuarticTwist, chart i))) = 0 := by
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3
  let T := projectiveFourSpaceTwist 4
  let L₀ := nativeExteriorSectionLinearMap projectiveFourOver 3 (chart i)
  let L₁ := tensorSectionLinearLeft M T (chart i) (twistFrameSection i 4)
  let x := ambientCoordinate i
  let c := fun j => coordinateContraction ℂ x (columnVector i j) i
  have hi : x i = 1 := coordinateHyperplaneLocalEquation_self (R := ℂ) i
  have hsum : (∑ j : Fin 5, x j • c j) = 0 :=
    (coordinateContraction_eq_columns ℂ x x i).symm.trans (coordinateContraction_radial ℂ x i hi)
  change (∑ j : Fin 5, (show Γ(projectiveFourSpace, chart i) from x j) • L₁ (L₀ (c j))) = 0
  calc
    _ = ∑ j : Fin 5, L₁ (L₀ (x j • c j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact ((congrArg L₁ (L₀.map_smul _ _)).trans (L₁.map_smul _ _)).symm
    _ = L₁ (∑ j : Fin 5, L₀ (x j • c j)) := (map_sum L₁ _ _).symm
    _ = L₁ (L₀ (∑ j : Fin 5, x j • c j)) := congrArg L₁ (map_sum L₀ _ _).symm
    _ = 0 := (congrArg (fun z => L₁ (L₀ z)) hsum).trans ((congrArg L₁ (map_zero L₀)).trans (map_zero L₁))

private abbrev structureSheaf := Line.Bundles.structureModule projectiveFourSpace

/-- The Euler relation before evaluation in the dual coordinate line. -/
def globalEulerRelationMap :
    structureSheaf ⊗ structureSheaf ⟶ positiveBundle.sheaf ⊗ projectiveThreeFormsQuarticTwist :=
  ∑ j : Fin 5, coordinateSection j ⊗ₘ globalContractionColumn j

set_option backward.isDefEq.respectTransparency false in
private theorem globalEulerRelationMap_local (i : Fin 5) :
    globalEulerRelationMap.val.app (op (chart i))
      (TensorSections.tensorSection structureSheaf structureSheaf (chart i)
        (1 : Γ(projectiveFourSpace, chart i)) (1 : Γ(projectiveFourSpace, chart i))) = 0 := by
  let U := chart i
  let p := TensorSections.tensorSection structureSheaf structureSheaf U
    (1 : Γ(projectiveFourSpace, U)) (1 : Γ(projectiveFourSpace, U))
  let F := sectionEvaluation projectiveFourSpace U
  let T := projectiveThreeFormsQuarticTwist
  let ξ : Γ(positiveBundle.sheaf, U) := (coordinateSection i).val.app (op U) (1 : Γ(projectiveFourSpace, U))
  let l := tensorSectionLinearRight positiveBundle.sheaf T U ξ
  let g (j : Fin 5) := coordinateSection j ⊗ₘ globalContractionColumn j
  have hEval (j : Fin 5) : F.map (g j) p =
      l ((show Γ(projectiveFourSpace, U) from ambientCoordinate i j) • localContractionColumn i j) := by
    let a : Γ(projectiveFourSpace, U) := ambientCoordinate i j
    let B := positiveBundle.sheaf
    have hMap := TensorFrameSections.tensorSection_map (X := projectiveFourSpace)
      (coordinateSection j) (globalContractionColumn j) U (1 : Γ(projectiveFourSpace, U)) (1 : Γ(projectiveFourSpace, U))
    have hScale := congrArg₂ (TensorSections.tensorSection B T U)
      (coordinateSection_local_scale i j) (globalContractionColumn_app i j)
    have hMove : TensorSections.tensorSection B T U (a • ξ) (localContractionColumn i j) =
        l (a • localContractionColumn i j) :=
      (TensorSectionBilinear.tensorSection_smul_left B T U a ξ (localContractionColumn i j)).trans
        (TensorSectionBilinear.tensorSection_smul_right B T U a ξ (localContractionColumn i j)).symm
    exact hMap.trans (hScale.trans hMove)
  change F.map (∑ j : Fin 5, g j) p = 0
  rw [F.map_sum]
  change (∑ j : Fin 5, F.map (g j)).hom p = 0
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  calc
    _ = ∑ j : Fin 5, l ((show Γ(projectiveFourSpace, U) from ambientCoordinate i j) •
        localContractionColumn i j) := Finset.sum_congr rfl (fun j _ => hEval j)
    _ = l (∑ j : Fin 5, (show Γ(projectiveFourSpace, U) from ambientCoordinate i j) •
        localContractionColumn i j) := (map_sum l _ _).symm
    _ = _ := (congrArg l (localContractionColumn_euler_relation i)).trans (map_zero l)

set_option backward.isDefEq.respectTransparency false in
theorem globalEulerRelationMap_zero : globalEulerRelationMap = 0 := by
  let T := positiveBundle.sheaf ⊗ projectiveThreeFormsQuarticTwist
  let E := TensorSections.unitObjTensorIso projectiveFourSpace
  let t : structureSheaf ⟶ T := E.inv ≫ globalEulerRelationMap
  have ht (i : Fin 5) : t.app (chart i) (1 : Γ(projectiveFourSpace, chart i)) = 0 := by
    let U := chart i
    let p := TensorSections.tensorSection structureSheaf structureSheaf U
      (1 : Γ(projectiveFourSpace, U)) (1 : Γ(projectiveFourSpace, U))
    have hE : E.hom.val.app (op U) p = (1 : Γ(projectiveFourSpace, U)) := by
      exact (TensorFrameSections.unitObjTensorIso_hom_tensorSection projectiveFourSpace U 1 1).trans
        (mul_one (1 : Γ(projectiveFourSpace, U)))
    have hInv : E.inv.val.app (op U) (1 : Γ(projectiveFourSpace, U)) = p :=
      (congrArg (fun x => E.inv.val.app (op U) x) hE.symm).trans
        (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E.symm (op U) p)
    change globalEulerRelationMap.val.app (op U) (E.inv.val.app (op U) (1 : Γ(projectiveFourSpace, U))) = _
    exact (congrArg (fun x => globalEulerRelationMap.val.app (op U) x) hInv).trans (globalEulerRelationMap_local i)
  obtain ⟨z, _, hz⟩ := SectionOverlap.Construction.SectionOverlapGluing.glue (X := projectiveFourSpace)
    T chart chartCover.exists_mem overlap (coordinateOpenOverlap_le_left (R := ℂ))
      (coordinateOpenOverlap_le_right (R := ℂ)) (coordinateOpenOverlap_eq (R := ℂ)) (fun _ => 0)
      (fun i k => (map_zero _).trans (map_zero _).symm)
  have hzero (i : Fin 5) : (0 : structureSheaf ⟶ T).app (chart i) (1 : Γ(projectiveFourSpace, chart i)) = 0 := rfl
  have h := (hz t ht).trans (hz 0 hzero).symm
  have hcomp : E.inv ≫ (0 : structureSheaf ⊗ structureSheaf ⟶ T) = 0 := comp_zero
  exact (cancel_epi E.inv).mp (h.trans hcomp.symm)

#print axioms localContractionColumn_compatible
#print axioms globalContractionColumn_exists
#print axioms globalContractionColumn_app
#print axioms localContractionColumn_euler_relation
#print axioms globalEulerRelationMap_zero

end

end MumfordUpstream.CubicProjectiveGlobalContractions
