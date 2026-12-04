import MumfordUpstream.CubicMovingRegularScheme
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

/-! The intrinsic middle intersection restriction on the literal
complex points of the smooth algebraic open. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set
open Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := cubicFamilyRegularTop q
private abbrev T := schemeComplexPointsFunctor.obj (movingCubicRegularOver q hJ)
private abbrev e : U q ≃ₜ T q hJ := movingCubicRegularPointHomeomorph q hJ
private abbrev i : U q ≅ T q hJ := TopCat.isoOfHomeo (e q hJ)

/-- Native regular restriction followed by analytification of the actual
smooth algebraic open, in degree four. -/
def cubicIH4ToAlgebraicRegularBetti : cubicFamilyIntersectionCohomology q 4 ⟶
    Basic.singularCohomology Q (T q hJ) 4 :=
  cubicFamilyIH4ToRegularBetti q hJ ≫ Functor.singularCohomologyPullback Q (i q hJ).inv 4

theorem cubicIH4ToAlgebraicRegularBetti_range :
    (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range =
      (compactSupportedCohomologyForget Q (T q hJ) 4).hom.range := by
  let f := compactSupportedCohomologyForget Q (U q) 4
  let f' := compactSupportedCohomologyForget Q (T q hJ) 4
  let a := compactSupportedCohomologyHomeomorphIso Q (X := T q hJ) (Y := U q) (e q hJ).symm 4
  let p := Functor.singularCohomologyPullback Q (i q hJ).inv 4
  let h := cubicFamilyIH4ToRegularBetti q hJ
  have hSquare : a.hom ≫ f' = f ≫ p :=
    compactSupportedCohomologyHomeomorphIso_forget Q (X := T q hJ) (Y := U q) (e q hJ).symm 4
  change (h ≫ p).hom.range = f'.hom.range
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    have hh : h.hom z ∈ f.hom.range := by
      rw [← cubicFamilyIH4ToRegularBetti_range_eq_compactSupport q hJ]
      exact ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := hh
    refine ⟨a.hom y,?_⟩
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hSquare) y
    change f'.hom (a.hom y) = p.hom (f.hom y) at he
    exact he.trans (congrArg p.hom hy)
  · rintro ⟨z,rfl⟩
    have hy : f.hom (a.inv z) ∈ h.hom.range := by
      rw [cubicFamilyIH4ToRegularBetti_range_eq_compactSupport q hJ]
      exact ⟨a.inv z,rfl⟩
    obtain ⟨y,hy⟩ := hy
    refine ⟨y,?_⟩
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hSquare) (a.inv z)
    change f'.hom (a.hom (a.inv z)) = p.hom (f.hom (a.inv z)) at he
    rw [a.inv_hom_id_apply] at he
    exact (congrArg p.hom hy).trans he.symm

#print axioms cubicIH4ToAlgebraicRegularBetti_range

end
end MumfordUpstream.CubicAmbientTopology
