import MumfordUpstream.CartierLogDifferentialSheaf
import Mathlib.Algebra.Homology.HomologicalComplex

/-! The logarithmic de Rham complex on the actual Cartier modules,
using the square-zero numerator differential in each affine chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev S (h : H (I := I)) (q : ℕ) :=
  (SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (cartierLogModule Z I.subschemeι q h)
private abbrev W (U : AffineLogDifferentialChart Z I) := U.U.1
private abbrev B := Opens.IsBasis (Set.range (W (Z := Z) (I := I)))

/-- The actual glued exterior differential has square zero. -/
theorem cartierLogDifferentialOnBasis_square (h : H (I := I)) (hB : B (I := I)) (q : ℕ) :
    cartierLogDifferentialOnBasis h q hB ≫ cartierLogDifferentialOnBasis h (q+1) hB = 0 := by
  let E := S h q
  let F := S h (q+2)
  let d₀ := cartierLogDifferentialOnBasis h q hB
  let d₁ := cartierLogDifferentialOnBasis h (q+1) hB
  apply (sheafToPresheaf _ _).map_injective
  apply TopCat.Sheaf.hom_ext E.obj F hB
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨w,rfl⟩ := (U.sections h q).surjective x
  change d₁.hom.app (op U.U.1) (d₀.hom.app (op U.U.1) (U.sections h q w)) = 0
  rw [cartierLogDifferentialOnBasis_app, cartierLogDifferentialOnBasis_app,
    nativeLogDifferential_square]
  exact (U.sections h (q+2)).map_zero

/-- The intrinsic algebraic logarithmic complex of additive sheaves. -/
def cartierLogSheafComplex (h : H (I := I)) (hB : B (I := I)) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z.left) ℕ :=
  CochainComplex.of (S h) (fun q => cartierLogDifferentialOnBasis h q hB)
    (cartierLogDifferentialOnBasis_square h hB)

#print axioms cartierLogSheafComplex

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
