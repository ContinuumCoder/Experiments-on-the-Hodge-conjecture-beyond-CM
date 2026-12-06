import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Complex.Basic
import OAI.AlgebraicGeometry.SheafCohomology.Projective.BaseCechAllDegrees
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleFinitePresentation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.LaurentDimensions

/-! # The line-bundle vanishing in the cubic calculation

The first fibrewise term in the calculation of `Ω⁴_Y(Z_λ)` is the
line bundle `𝒪(-2)` on projective four-space. Its acyclicity follows
from the homogeneous Laurent Čech calculation and the comparison to
actual sheaf cohomology.
-/

namespace MumfordUpstream.CubicProjectiveVanishing

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveFourSpaceTwist (d : ℤ) :=
  TwistPowers.MvPolynomial.coordinateHyperplaneTwist (R := ℂ) (0 : Fin 5) d

theorem projectiveFourSpace_twist_acyclic (d : ℤ) (hd₀ : -5 < d) (hd₁ : d < 0) (n : ℕ) :
    Subsingleton (AffineH.Projective.H (projectiveFourSpaceTwist d) n) := by
  let M := projectiveFourSpaceTwist d
  let π := MvPolynomialClosure.MvPolynomial.homogeneousProjπ (R := ℂ) (σ := Fin 5)
  let U := StandardCech.MvPolynomial.coordinateOpenCover (R := ℂ) (σ := Fin 5)
  let : M.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwist_isInvertible (R := ℂ) (0 : Fin 5) d)
  let e := BaseCechAllDegrees.orderedBaseCechHomologyAffineHLinearEquiv π M U
    (IsOpenCover.mk (StandardCech.MvPolynomial.iSup_coordinateOpenCover_eq_top (R := ℂ) (σ := Fin 5)))
    (StandardCech.MvPolynomial.coordinateOpenCover_isAffineOpen (R := ℂ)) n
  let h := (HomologicalComplex.homologyFunctor _ (.up ℕ) n).mapIso
    (TwistCech.MvPolynomial.coordinateHyperplaneTwistOrderedBaseCechComplexIso (R := ℂ) (0 : Fin 5) d ≪≫
      TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplexIso (R := ℂ) (0 : Fin 5) d)
  have hLaurent : Subsingleton
      ((TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplex (R := ℂ) (0 : Fin 5) d).homology n) := by
    cases n with
    | zero => exact LaurentZeroNegative.MvPolynomial.homogeneousLaurentHZero_subsingleton_of_neg (0 : Fin 5) d hd₁
    | succ n =>
      exact LaurentDimensions.MvPolynomial.coordinateHomogeneousLaurentPositiveHomology_subsingleton_of_degree_gt
        (0 : Fin 5) d n (by simpa using hd₀)
  refine ⟨fun a b => (e.symm.trans h.toLinearEquiv).injective ?_⟩
  exact @Subsingleton.elim _ hLaurent _ _

/-- The vanishing for `Ω⁴(3) ≅ 𝒪(-2)` used in §2.3. -/
theorem projectiveFourSpace_O_neg_two_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H (projectiveFourSpaceTwist (-2)) n) :=
  projectiveFourSpace_twist_acyclic (-2) (by norm_num) (by norm_num) n

#print axioms projectiveFourSpace_O_neg_two_acyclic

end

end MumfordUpstream.CubicProjectiveVanishing
