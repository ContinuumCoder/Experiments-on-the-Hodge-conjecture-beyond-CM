import Mumford.ProjectiveTopVolume
import MumfordUpstream.CubicProjectiveGlobalContractions

/-! # The global homogeneous volume in `Ω⁴(5)` -/

namespace MumfordUpstream.CubicProjectiveTopForms

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveKoszul CubicProjectiveForms CubicProjectiveOverlap
open CubicProjectiveVanishing CubicProjectiveAmbientCharts CubicProjectiveTwistedContractionSections
open CubicProjectiveExteriorSections CubicProjectiveTwistFrames
open Mumford.ProjectiveVolumeContraction Mumford.ProjectiveTopVolume
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] sectionAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

abbrev nativeFourForms := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 4
abbrev quinticTwist := projectiveFourSpaceTwist 5
abbrev nativeFourFormsQuinticTwist := nativeFourForms ⊗ quinticTwist

def chartTopForm (i : Fin 5) : ⋀[ambientChartAlgebra i]^4 Ω[ambientChartAlgebra i⁄ℂ] :=
  coordinateTopForm ℂ (ambientCoordinate i) i

def chartQuinticVolume (i : Fin 5) : Γ(nativeFourFormsQuinticTwist, chart i) :=
  TensorSections.tensorSection nativeFourForms quinticTwist (chart i)
    (nativeExteriorSection projectiveFourOver 4 (chart i) (chartTopForm i)) (twistFrameSection i 5)

/-- The equality of volume trivialisations in the actual overlap ring. -/
theorem overlap_coordinateTopForm_transition (i k : Fin 5) :
    coordinateTopForm ℂ (rightCoordinate i k) k =
      (↑(transitionUnit i k)⁻¹ : overlapAlgebra i k) ^ 5 • coordinateTopForm ℂ (leftCoordinate i k) i := by
  classical
  let A := overlapAlgebra i k
  let u := transitionUnit i k
  let : Algebra.IsStandardSmooth ℂ A := overlap_isStandardSmooth i k
  let I := Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis I A Ω[A⁄ℂ] := Module.Free.chooseBasis A Ω[A⁄ℂ]
  have hy : rightCoordinate i k = (↑u⁻¹ : A) • leftCoordinate i k := by
    funext j
    simpa only [Pi.smul_apply, smul_eq_mul] using rightCoordinate_eq_inverse_mul i k j
  have hk : rightCoordinate i k k = 1 := by
    rw [rightCoordinate_eq_inverse_mul, ← transitionUnit_eq_leftCoordinate, Units.inv_mul]
  apply coordinateTopForm_transition ℂ b _ _ i k u (leftCoordinate_at_pivot i k) hk hy
  intro D
  funext j
  rw [chartLift_apply, derivation_transition i k j, rightCoordinate_eq_inverse_mul i k j]
  simp only [smul_eq_mul]
  ring

theorem formsMap_coordinateTopForm {A B : CommAlgCat.{0} ℂ}
    (f : A ⟶ B) (x : Fin 5 → A) (i : Fin 5) :
    formsMap f 4 (coordinateTopForm ℂ x i) = coordinateTopForm ℂ (f ∘ x) i := by
  rw [coordinateTopForm, formsMap_smul, formsMap_mk, coordinateTopForm]
  simp only [map_pow, map_neg, map_one, oneFormsMap_D, Function.comp_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem chartQuinticVolume_compatible (i k : Fin 5) :
    nativeFourFormsQuinticTwist.presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op
      (chartQuinticVolume i) =
    nativeFourFormsQuinticTwist.presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op
      (chartQuinticVolume k) := by
  let W := overlap i k
  let u := transitionUnit i k
  let l := coordinateOpenOverlap_le_left (R := ℂ) i k
  let k' := coordinateOpenOverlap_le_right (R := ℂ) i k
  let A := overlapAlgebra i k
  let r : Γ(projectiveFourSpace, W) := (u ^ (-(5 : ℤ))).val
  let s : Γ(projectiveFourSpace, W) := (u ^ (5 : ℤ)).val
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf projectiveFourOver 4
  let θ := nativeExteriorSection projectiveFourOver 4 W
  let p := nativeExteriorSection projectiveFourOver 4 (chart i) (chartTopForm i)
  let q := nativeExteriorSection projectiveFourOver 4 (chart k) (chartTopForm k)
  let a : Γ(quinticTwist, W) := quinticTwist.presheaf.map (homOfLE l).op (twistFrameSection i 5)
  let b : Γ(quinticTwist, W) := quinticTwist.presheaf.map (homOfLE k').op (twistFrameSection k 5)
  have hru : (show A from r) = (↑u⁻¹ : A) ^ 5 := by
    change (↑(u ^ (-(5 : ℤ))) : A) = _
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have hrs : r * s = 1 := by
    have h := (zpow_add u (-(5 : ℤ)) (5 : ℤ)).symm.trans (by rw [neg_add_cancel, zpow_zero])
    exact congrArg Units.val h
  have hl : P.map (homOfLE l).op (chartTopForm i) = coordinateTopForm ℂ (leftCoordinate i k) i :=
    formsMap_coordinateTopForm (leftRestriction i k) (ambientCoordinate i) i
  have hk : P.map (homOfLE k').op (chartTopForm k) = coordinateTopForm ℂ (rightCoordinate i k) k :=
    formsMap_coordinateTopForm (rightRestriction i k) (ambientCoordinate k) k
  have hform : P.map (homOfLE k').op (chartTopForm k) = r • P.map (homOfLE l).op (chartTopForm i) := by
    rw [hk, hl]
    exact (overlap_coordinateTopForm_transition i k).trans
      (congrArg (fun t : A => t • coordinateTopForm ℂ (leftCoordinate i k) i) hru.symm)
  have hq : nativeFourForms.presheaf.map (homOfLE k').op q =
      r • nativeFourForms.presheaf.map (homOfLE l).op p := by
    rw [nativeExteriorSection_restrict, nativeExteriorSection_restrict]
    exact (congrArg θ hform).trans (nativeExteriorSection_smul projectiveFourOver 4 W r _)
  have hb : b = s • a := twistFrameSection_transition i k 5
  let t := TensorSections.tensorSection nativeFourForms quinticTwist W
  let v := nativeFourForms.presheaf.map (homOfLE l).op p
  symm
  calc
    _ = t (r • v) (s • a) :=
      (TensorSections.tensorSection_restrict nativeFourForms quinticTwist k' q (twistFrameSection k 5)).trans
        (congrArg₂ t hq hb)
    _ = (r * s) • t v a := TensorSectionBilinear.tensorSection_smul_both _ _ W r s v a
    _ = t v a := (congrArg (fun c => c • t v a) hrs).trans (one_smul _ _)
    _ = _ := (TensorSections.tensorSection_restrict nativeFourForms quinticTwist l p (twistFrameSection i 5)).symm

private theorem globalQuinticVolume_exists :
    ∃ g : Line.Bundles.structureModule projectiveFourSpace ⟶ nativeFourFormsQuinticTwist,
      ∀ i, g.app (chart i) (1 : Γ(projectiveFourSpace, chart i)) = chartQuinticVolume i :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := projectiveFourSpace)
    nativeFourFormsQuinticTwist chart chartCover.exists_mem overlap
    (coordinateOpenOverlap_le_left (R := ℂ)) (coordinateOpenOverlap_le_right (R := ℂ))
    (coordinateOpenOverlap_eq (R := ℂ)) chartQuinticVolume chartQuinticVolume_compatible).exists

/-- The homogeneous volume defines a global section of the actual sheaf `Ω⁴(5)`. -/
def globalQuinticVolume : Line.Bundles.structureModule projectiveFourSpace ⟶ nativeFourFormsQuinticTwist :=
  globalQuinticVolume_exists.choose

theorem globalQuinticVolume_app (i : Fin 5) :
    globalQuinticVolume.app (chart i) (1 : Γ(projectiveFourSpace, chart i)) = chartQuinticVolume i :=
  globalQuinticVolume_exists.choose_spec i

#print axioms overlap_coordinateTopForm_transition
#print axioms chartQuinticVolume_compatible
#print axioms globalQuinticVolume_app

end

end MumfordUpstream.CubicProjectiveTopForms
