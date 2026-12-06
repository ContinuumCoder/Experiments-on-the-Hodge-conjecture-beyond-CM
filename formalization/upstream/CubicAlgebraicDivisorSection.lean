import MumfordUpstream.CubicAlgebraicDivisorCharts
import MumfordUpstream.CubicRelativeTwistFrames
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SectionOverlap

/-! # The regular local equations assemble to the actual cubic twist section -/

namespace MumfordUpstream.CubicAlgebraicDivisorSection

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Opposite
open CubicAlgebraicDivisorCharts CubicRelativeEuler CubicRelativeTwistFrames
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {B : Type} [CommRing B]

private abbrev A := homogeneousSubmodule (Fin 5) B
private abbrev chart := relativeChart B
private abbrev W := relativeOverlap B

private def leftFractionMap (i k : Fin 5) :
    Away (A (B := B)) (X i) →+* Away (A (B := B)) (X i * X k) :=
  awayMap (A (B := B)) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B k) rfl

private def rightFractionMap (i k : Fin 5) :
    Away (A (B := B)) (X k) →+* Away (A (B := B)) (X i * X k) :=
  awayMap (A (B := B)) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i) (mul_comm _ _)

private def ratioFraction (i k : Fin 5) : Away (A (B := B)) (X i) :=
  Away.mk (A (B := B)) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i) 1
    (X k) (by simpa using SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B k)

private theorem ratioFraction_eq_section (i k : Fin 5) :
    (Proj.awayToSection (A (B := B)) (X i)).hom (ratioFraction i k) = coordinateHyperplaneLocalEquation (R := B) i k := by
  classical
  by_cases hki : k = i
  · subst k
    rw [coordinateHyperplaneLocalEquation_self]
    have h : ratioFraction (B := B) i i = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [ratioFraction, Away.val_mk, HomogeneousLocalization.val_one]
      convert Localization.mk_self_mk (X i : MvPolynomial (Fin 5) B)
        (show X i ∈ Submonoid.powers (X i : MvPolynomial (Fin 5) B) from ⟨1, pow_one _⟩) using 1
      apply congrArg (Localization.mk (X i : MvPolynomial (Fin 5) B))
      exact Subtype.ext (pow_one _)
    rw [h, map_one]
  · rw [coordinateHyperplaneLocalEquation_of_ne i k hki]
    rfl

private theorem homogeneousFraction_transition (F : A (B := B) 3) (i k : Fin 5) :
    leftFractionMap i k (cubicChartFraction F i) =
      leftFractionMap i k (ratioFraction i k) ^ 3 * rightFractionMap i k (cubicChartFraction F k) := by
  apply HomogeneousLocalization.val_injective
  let g := SpaceChart.HomogeneousLocalization.valRingHom
    (𝒜 := A (B := B)) (Submonoid.powers (X i * X k))
  change g (leftFractionMap i k (cubicChartFraction F i)) =
    g (leftFractionMap i k (ratioFraction i k) ^ 3 * rightFractionMap i k (cubicChartFraction F k))
  simp only [map_mul, map_pow, g, SpaceChart.HomogeneousLocalization.valRingHom_apply,
    leftFractionMap, rightFractionMap, cubicChartFraction, ratioFraction,
    HomogeneousLocalization.awayMap_mk, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem chartEquation_transition (F : A (B := B) 3) (i k : Fin 5) :
    (relativeProjectiveFour B).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op (cubicChartEquation F i) =
      (show Γ(relativeProjectiveFour B, W (B := B) i k) from (coordinateOpenTransitionUnit (R := B) i k).val) ^ 3 *
        (relativeProjectiveFour B).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op
          (cubicChartEquation F k) := by
  let R := B
  let X := relativeProjectiveFour R
  let U := W (B := R) i k
  let q := (Proj.awayToSection (A (B := R)) (MvPolynomial.X i * MvPolynomial.X k)).hom
  let L := leftFractionMap (B := R) i k
  let J := rightFractionMap (B := R) i k
  let p := cubicChartFraction F i
  let r := ratioFraction (B := R) i k
  let s := cubicChartFraction F k
  let hi := coordinateOpenOverlap_le_left (R := R) i k
  let hk := coordinateOpenOverlap_le_right (R := R) i k
  have hl := Proj.awayMap_awayToSection (A (B := R))
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R k)
    (rfl : MvPolynomial.X i * MvPolynomial.X k = MvPolynomial.X i * MvPolynomial.X k)
  have hr := Proj.awayMap_awayToSection (A (B := R))
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R i)
    (mul_comm (MvPolynomial.X i) (MvPolynomial.X k))
  have hP : q (L p) = X.presheaf.map (homOfLE hi).op (cubicChartEquation F i) :=
    congrArg (fun a => a.hom p) hl
  have hS : q (J s) = X.presheaf.map (homOfLE hk).op (cubicChartEquation F k) :=
    congrArg (fun a => a.hom s) hr
  have hR : q (L r) = (show Γ(X, U) from (coordinateOpenTransitionUnit (R := R) i k).val) :=
    (congrArg (fun a => a.hom r) hl).trans
      (congrArg (X.presheaf.map (homOfLE hi).op) (ratioFraction_eq_section (B := R) i k))
  calc
    _ = q (L p) := hP.symm
    _ = q (L r ^ 3 * J s) := congrArg q (homogeneousFraction_transition F i k)
    _ = q (L r) ^ 3 * q (J s) := (map_mul q _ _).trans (congrArg (· * q (J s)) (map_pow q _ _))
    _ = _ := congrArg₂ (fun a b : Γ(X, U) => a ^ 3 * b) hR hS

private def localCubicSection (F : A (B := B) 3) (i : Fin 5) : Γ(relativeTwist B 3, chart (B := B) i) :=
  (show Γ(relativeProjectiveFour B, chart (B := B) i) from cubicChartEquation F i) • relativeTwistFrameSection B i 3

set_option backward.isDefEq.respectTransparency false in
theorem localCubicSection_compatible (F : A (B := B) 3) (i k : Fin 5) :
    (relativeTwist B 3).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op (localCubicSection F i) =
      (relativeTwist B 3).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op (localCubicSection F k) := by
  let X := relativeProjectiveFour B
  let U := W (B := B) i k
  let L := relativeTwist B 3
  let hi := (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op
  let hk := (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op
  let a : Γ(X, U) := X.presheaf.map hi (cubicChartEquation F i)
  let b : Γ(X, U) := X.presheaf.map hk (cubicChartEquation F k)
  let u : Γ(X, U) := (coordinateOpenTransitionUnit (R := B) i k).val
  let p := L.presheaf.map hi (relativeTwistFrameSection B i 3)
  let q := L.presheaf.map hk (relativeTwistFrameSection B k 3)
  have hq : (show Γ(L, U) from q) = u ^ 3 • (show Γ(L, U) from p) := by
    simpa only [zpow_ofNat, Units.val_pow_eq_pow_val] using relativeTwistFrameSection_transition B i k 3
  have ha : a = u ^ 3 * b := chartEquation_transition F i k
  rw [localCubicSection, L.map_smul, localCubicSection, L.map_smul]
  change a • (show Γ(L, U) from p) = b • (show Γ(L, U) from q)
  rw [ha, hq, smul_smul, mul_comm]

private theorem cubicSection_exists (F : A (B := B) 3) :
    ∃ g : Line.Bundles.structureModule (relativeProjectiveFour B) ⟶ relativeTwist B 3,
      ∀ i, g.app (chart (B := B) i) (1 : Γ(relativeProjectiveFour B, chart (B := B) i)) = localCubicSection F i :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := relativeProjectiveFour B)
    (relativeTwist B 3) (chart (B := B)) (relativeChartCover B).exists_mem (W (B := B))
    (coordinateOpenOverlap_le_left (R := B)) (coordinateOpenOverlap_le_right (R := B))
    (coordinateOpenOverlap_eq (R := B)) (localCubicSection F) (localCubicSection_compatible F)).exists

def cubicTwistSection (F : A (B := B) 3) := (cubicSection_exists F).choose

theorem cubicTwistSection_app (F : A (B := B) 3) (i : Fin 5) :
    (cubicTwistSection F).app (chart (B := B) i) (1 : Γ(relativeProjectiveFour B, chart (B := B) i)) = localCubicSection F i :=
  (cubicSection_exists F).choose_spec i

#print axioms chartEquation_transition
#print axioms cubicTwistSection_app

end

end MumfordUpstream.CubicAlgebraicDivisorSection
