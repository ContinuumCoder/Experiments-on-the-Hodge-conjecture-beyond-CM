import MumfordUpstream.CubicWitnessStrictNewtonLocal
import MumfordUpstream.CubicAlgebraicFormsModel
import MumfordUpstream.SmoothFromClosedPointCharts

/-! The actual compact strict divisor is of finite presentation over
the complex numbers. Its smoothness can therefore be checked on
closed points using affine étale charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

abbrev witnessStrictStructure : witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶ Spec (.of ℂ) :=
  witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫
    (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex

instance witnessStrictStructure_finitePresentation :
    LocallyOfFinitePresentation (witnessStrictStructure h₀ h₁ hA hdet D hD) := by
  let a := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  let b := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
  let : IsClosedImmersion a :=
    inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : IsProper b := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  change LocallyOfFinitePresentation (a ≫ b ≫ cubicAmbientToComplex)
  exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType
    (f := a ≫ b ≫ cubicAmbientToComplex)).mpr inferInstance

theorem witnessStrictStructure_smooth_of_closedPointCharts
    (h : ∀ (p : Spec (.of ℂ) ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD),
      p ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _ →
      ∃ (T : Scheme.{0}) (q : T ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD) (t : T),
        Etale q ∧ Smooth (q ≫ witnessStrictStructure h₀ h₁ hA hdet D hD) ∧ q t = p (IsLocalRing.closedPoint ℂ)) :
    Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD) :=
  smooth_of_closedPoint_etaleCharts _ h

#print axioms witnessStrictStructure_finitePresentation
#print axioms witnessStrictStructure_smooth_of_closedPointCharts

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
