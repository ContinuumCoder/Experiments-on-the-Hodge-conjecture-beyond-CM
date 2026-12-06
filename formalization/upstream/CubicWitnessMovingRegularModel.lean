import MumfordUpstream.CubicMovingRegularAmbientScheme
import MumfordUpstream.CubicWitnessRegularManifold
import MumfordUpstream.CubicWitnessFamilyFibre
import MumfordUpstream.CubicWitnessStrictFilteredOpen
import MumfordUpstream.CubicWitnessModificationAnalytic

/-! The general family's regular fibre at the witness is the original
algebraic regular locus, with its map to the same compact ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAmbientTopology CubicProjectiveTopology
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.CubicDivisorTransition Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev q := cubicWitnessPlaneParameter
private abbrev A := compactAmbientSchemeOver
private abbrev a := coefficients q.rows q.2
private abbrev d (c : CubicCoefficients ℂ) := cubicDivisorToAmbient c

theorem witnessMovingAmbientDeletedPoints_eq : movingAmbientDeletedPoints q = witnessCompactPoints := by
  change Set.range _ = Set.range _
  apply congrArg Set.range
  funext j
  change schemeComplexPoints.underlying (compactAmbientPointHomeomorph (movingSectionAmbientPoint q.rows q.2 j)) = _
  rw [movingSectionAmbientPoint_at_witness]
  rw [show witnessInclusion (if j = 0 then compactWitnessPoint0 else compactWitnessPoint1) =
      compactWitnessAmbientSingularPoint j by fin_cases j <;> rfl]
  exact (underlying_eq_center (compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint j)) j).mpr
    (compactAmbientPointHomeomorph.symm_apply_apply _)

theorem witnessMovingAmbientRegularOpen_eq : movingRegularAmbientOpen q = witnessModelOutside := by
  apply Opens.ext
  exact congrArg Set.compl witnessMovingAmbientDeletedPoints_eq

private abbrev overOn (c : CubicCoefficients ℂ) (U : (cubicFamilyAlgebraicOver c).left.Opens) :=
  Over.mk (U.ι ≫ (cubicFamilyAlgebraicOver c).hom)

private def immersionOn (c : CubicCoefficients ℂ) (U : (cubicFamilyAlgebraicOver c).left.Opens) :
    overOn c U ⟶ A := Over.homMk (U.ι ≫ d c) (Category.assoc _ _ _)

private abbrev overAlong (c : CubicCoefficients ℂ) (U : A.left.Opens) := overOn c (d c ⁻¹ᵁ U)
private abbrev immersionAlong (c : CubicCoefficients ℂ) (U : A.left.Opens) := immersionOn c (d c ⁻¹ᵁ U)

private theorem regularOpenIso_of_equalEquations {c b : CubicCoefficients ℂ} {U V : A.left.Opens}
    {T : (cubicFamilyAlgebraicOver c).left.Opens} (hc : c = b) (h : U = V) (ht : T = d c ⁻¹ᵁ U) :
    ∃ e : overOn c T ≅ overAlong b V, e.hom ≫ immersionAlong b V = immersionOn c T := by
  subst b V T
  exact ⟨Iso.refl _,Category.id_comp _⟩

variable (hJ : cubicProjectiveJacobianLocus a = Set.range (movingSectionAmbientPoint q.rows q.2))

/-- Identification over the original ambient scheme, retaining the
specified immersion of the regular cubic into that scheme. -/
theorem exists_witnessMovingRegularIso : ∃ e : movingCubicRegularOver q hJ ≅ witnessOriginalRegularOver,
    e.hom ≫ witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion =
      movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion a := by
  have ha : a = witnessCoefficients := coefficients_at_witness
  exact regularOpenIso_of_equalEquations (T := movingCubicRegularOpen q hJ) ha witnessMovingAmbientRegularOpen_eq
    (movingRegularAmbientOpen_preimage q hJ).symm

#print axioms exists_witnessMovingRegularIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
