import MumfordUpstream.AnalyticExteriorUnitSections
import MumfordUpstream.AffineOrdinaryExteriorSections

/-! The analytic numerator of a realized principal log section is
the ordinary affine exterior realization of its unscaled numerator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.AffineNativeForms MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable (A : Type) [CommRing A] [Algebra ℂ A]

theorem affineTopLogNumeratorEquiv_symm_val
    (q : ℕ) (g : A) (w : logNumeratorLattice (K := ℂ) q g) :
    ((affineTopLogNumeratorEquiv A q g).symm w).val =
      formsMap (CommAlgCat.ofHom (affineTopSectionAlgEquiv A).symm.toAlgHom) q w.val :=
  rfl

variable [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]

theorem affineAnalyticCartierNumerator_unit_readout (V : Opens (schemeComplexPoints (affineOver A)))
    (q : ℕ) (g : A) (hg : IsRegular g) (w : logNumeratorLattice (K := ℂ) q g) :
    (affineAnalyticCartierNumerator A g q hg).val.app (op V)
        (analyticUnitSectionOn (affineOver A) V (affineLogNumeratorSection A q g hg w)) =
      nativeExteriorRealizationOn (affineOver A) V q (affineOrdinaryExteriorSection A q w.val) := by
  rw [affineAnalyticCartierNumerator_apply_unitOn]
  exact congrArg (fun v => nativeExteriorRealizationOn (affineOver A) V q
    (MumfordUpstream.CubicProjectiveExteriorSections.nativeExteriorSection (affineOver A) q ⊤ v))
    (affineTopLogNumeratorEquiv_symm_val A q g w)

#print axioms affineAnalyticCartierNumerator_unit_readout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
