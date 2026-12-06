import MumfordUpstream.AlgebraicConormalModuleSheaf
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.KernelSquare

/-! Pullback of the native conormal obstruction on sections of
every open in a commuting square of schemes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Over complexBase} {E E' : Scheme.{0}}
  (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
  (h : g ≫ c = d ≫ f.left) (U : Y.left.Opens)

attribute [local instance] sectionAlgebra

private abbrev A := sectionRing Y (op U)
private abbrev B := sectionRing X (op (f.left ⁻¹ᵁ U))
private abbrev I := conormalIdeal Y c (op U)
private abbrev J := conormalIdeal X d (op (f.left ⁻¹ᵁ U))

include g h in
/-- A function vanishing on the target divisor pulls back to a
function vanishing on the source divisor. -/
theorem conormalIdeal_pullback :
    I c U ≤ (J d f U).comap (sectionPullback f U).toRingHom :=
  fun a ha => KernelSquare.BundleCycles.schemeKernelSquare_mem c d f.left g h U a ha

include g h in
/-- The target conormal quotient maps to the source quotient by
pulling back the native representative. -/
def conormalQuotientPullback (q : ℕ) :
    letI : Algebra (A U) (B f U) := (sectionPullback f U).toRingHom.toAlgebra
    idealFormQuotient ℂ (I c U) q →ₗ[A U] idealFormQuotient ℂ (J d f U) q := by
  let : Algebra (A U) (B f U) := (sectionPullback f U).toRingHom.toAlgebra
  let : IsScalarTower ℂ (A U) (B f U) :=
    IsScalarTower.of_algebraMap_eq (fun z => (sectionPullback f U).commutes z |>.symm)
  exact idealFormQuotientRestriction (I c U) (J d f U) (conormalIdeal_pullback c d f g h U) q

include g h in
/-- On every open, the actual conormal obstruction of a tensor of an
ideal section and an exterior form commutes with the scheme pullback. -/
theorem conormalQuotientPullback_wedge (q : ℕ) (a : I c U) (w : exteriorForms Y q (op U)) :
    conormalQuotientPullback c d f g h U (q+1) (idealQuotientLogWedge (I c U) q a w) =
      idealQuotientLogWedge (J d f U) q
        ⟨sectionPullback f U a.val, conormalIdeal_pullback c d f g h U a.property⟩
        (formsMap (CommAlgCat.ofHom (sectionPullback f U)) q w) := by
  let : Algebra (A U) (B f U) := (sectionPullback f U).toRingHom.toAlgebra
  let : IsScalarTower ℂ (A U) (B f U) :=
    IsScalarTower.of_algebraMap_eq (fun z => (sectionPullback f U).commutes z |>.symm)
  have hW : coefficientExteriorMap ℂ (A U) (B f U) q w =
      formsMap (CommAlgCat.ofHom (sectionPullback f U)) q w := by
    rfl
  rw [← hW]
  exact idealQuotientLogWedge_restrict (I c U) (J d f U) (conormalIdeal_pullback c d f g h U) q a w

#print axioms conormalIdeal_pullback
#print axioms conormalQuotientPullback_wedge

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
