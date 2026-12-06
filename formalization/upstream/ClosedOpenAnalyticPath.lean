import MumfordUpstream.CartierResidueOpenAlgebraSquare
import MumfordUpstream.AnalyticClosedStructureChange
import MumfordUpstream.AnalyticOpenModuleRestrictionUnit

/-! Naturality of the analytification map for a closed square over an
open immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem closedOpenAnalyticPath {X Y C D : Over complexBase} (f : X ⟶ Y)
    (i : C ⟶ Y) (j : D ⟶ X) (u : D ⟶ C) (h : j.left ≫ f.left = u.left ≫ i.left) :
    schemeComplexPointsFunctor.map j ≫ (Analytification.Base.analytificationMap X ≫ f.left.base) =
      (Analytification.Base.analytificationMap D ≫ u.left.base) ≫ i.left.base := by
  let s := schemeComplexPointsFunctor.map j
  let a := Analytification.Base.analytificationMap X
  let d := Analytification.Base.analytificationMap D
  have hNat : s ≫ a = d ≫ j.left.base := Analytification.Base.analytificationMap_naturality j
  have hBase : j.left.base ≫ f.left.base = u.left.base ≫ i.left.base :=
    congrArg (fun v => v.base) h
  calc
    s ≫ (a ≫ f.left.base) = (s ≫ a) ≫ f.left.base := (Category.assoc _ _ _).symm
    _ = (d ≫ j.left.base) ≫ f.left.base := congrArg (· ≫ f.left.base) hNat
    _ = d ≫ (j.left.base ≫ f.left.base) := Category.assoc _ _ _
    _ = d ≫ (u.left.base ≫ i.left.base) := congrArg (d ≫ ·) hBase
    _ = (d ≫ u.left.base) ≫ i.left.base := (Category.assoc _ _ _).symm

section

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left]
  {C D : Scheme.{0}} (i : C ⟶ Y.left) (j : D ⟶ X.left)
  (u : D ⟶ C) [IsOpenImmersion u] (h : j ≫ f.left = u ≫ i)

theorem closedAffineOpenMap_isOpenImmersion : IsOpenImmersion (closedAffineOpenMap f i j u h).left :=
  inferInstanceAs (IsOpenImmersion u)

set_option linter.defProp false in
def closedOpenAnalyticPath_ofSchemes :=
  closedOpenAnalyticPath f (closedMapFromComposedStructure Y i) (closedMapFromComposedStructure X j)
    (closedAffineOpenMap f i j u h) h

end

#print axioms closedOpenAnalyticPath_ofSchemes

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
