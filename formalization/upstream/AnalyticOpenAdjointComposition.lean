import MumfordUpstream.AnalyticOpenAdjointSections

/-! Reading the adjoint of a composite on the actual image open. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev Ox := StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev Oy := StructureMorphism.analyticHolomorphicStructureSheaf Y
private abbrev P := Opens.map (schemeComplexPointsFunctor.map f)
private abbrev F := openImageFunctor f
private abbrev L := analyticOpenModuleRestriction f
private abbrev d := analyticOpenModuleRestrictionAdjunction f

theorem analyticOpenModuleAdjoint_apply_composition_of_eq
    {M : SheafOfModules.{0} Oy} {N K : SheafOfModules.{0} Ox}
    (m₁ : (L f).obj M ⟶ K) (m₂ : K ⟶ N) (V : Opens (schemeComplexPoints X))
    (a : M.val.obj (op ((F f).obj V)))
    (v : N.val.obj (op ((P f).obj ((F f).obj V))))
    (h : v = ((d f).homEquiv _ _ (m₁ ≫ m₂)).val.app (op ((F f).obj V)) a) :
    N.val.map (eqToHom (congrArg op (preimage_openImage f V))) v =
      m₂.val.app (op V) (m₁.val.app (op V) a) := by
  rw [h]
  exact analyticOpenModuleAdjoint_apply_openImage f (m₁ ≫ m₂) V a

#print axioms analyticOpenModuleAdjoint_apply_composition_of_eq

end
end MumfordUpstream.AnalyticOpenModuleRestriction
