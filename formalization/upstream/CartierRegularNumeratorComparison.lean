import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.CartierRegularNumeratorInclusion

/-! The intrinsic kernel inclusion from ordinary forms is the inclusion
defined by the actual local algebraic logarithmic cochain. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option maxRecDepth 16000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

theorem cartierRegularNumeratorInclusion_eq_intrinsic
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι))
    (hB : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1))) (q : ℕ) :
    cartierRegularNumeratorInclusion h hB q = regularToCartierLogModule Z I.subschemeι q h := by
  apply ModuleSheafBasisGluing.hom_ext (fun U : AffineLogDifferentialChart Z I => U.U.1) hB _ _
  intro U x
  obtain ⟨w,rfl⟩ := (ordinaryFrame_bijective U q).surjective x
  exact (cartierRegularNumeratorInclusion_unit h hB q U w).trans
    (regularToCartierLogModule_affineNumerator Z I.subschemeι q U.U U.t U.conormal_principal U.regular h w).symm

#print axioms cartierRegularNumeratorInclusion_eq_intrinsic

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
