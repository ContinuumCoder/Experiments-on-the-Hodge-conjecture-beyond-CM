import MumfordUpstream.HolomorphicFreeModuleGenerators
import MumfordUpstream.RingedFreeCoordinateRestriction

/-! Dense open restriction detects both actual holomorphic functions and
the sections of an analytified finite free module. -/

namespace MumfordUpstream.HolomorphicFreeModuleGenerators

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.RingedFreeSectionGenerators
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- The literal restriction map of the holomorphic structure sheaf is
injective whenever the smaller open is dense in the larger one. -/
theorem holomorphicStructure_restrict_injective {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {U V : Opens M} (h : V ≤ U)
    (hD : DenseRange (Opens.inclusion h)) :
    Function.Injective ((ManifoldHolomorphicModuleSheaf.manifoldHolomorphicStructureSheaf E M).obj.map
      (homOfLE h).op) := by
  intro f g hfg
  let f₀ : C^∞⟮𝓘(ℂ,E), U; 𝓘(ℂ), ℂ⟯ := f
  let g₀ : C^∞⟮𝓘(ℂ,E), U; 𝓘(ℂ), ℂ⟯ := g
  change f₀ = g₀
  apply ContMDiffMap.ext
  intro x
  let S : Set U := {y | f₀ y = g₀ y}
  have hClosed : IsClosed S := isClosed_eq f₀.property.continuous g₀.property.continuous
  have hSub : Set.range (Opens.inclusion h) ⊆ S := by
    rintro _ ⟨y,rfl⟩
    exact congrArg (fun k : C^∞⟮𝓘(ℂ,E), V; 𝓘(ℂ), ℂ⟯ => k y) hfg
  have hx : x ∈ closure (Set.range (Opens.inclusion h)) := hD x
  exact closure_minimal hSub hClosed hx

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev H := Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev T : TopCat.{0} := TopCat.of (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X)
private abbrev L := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification X

theorem analyticFiniteFree_restrict_injective {I : Type} [Fintype I] [DecidableEq I]
    {N : X.left.Modules} (e : N ≅ SheafOfModules.free (R := X.left.ringCatSheaf) I)
    {U V : Opens (T X)} (h : V ≤ U) (hD : DenseRange (Opens.inclusion h)) :
    Function.Injective (((L X).obj N).val.map (homOfLE h).op) := by
  let E := (L X).mapIso e ≪≫ analyticFreeModuleIso X I
  let ev := SheafOfModules.evaluation.{0} (H X) (op U)
  let r := (homOfLE h).op
  have hH : Function.Injective ((H X).obj.map r) := holomorphicStructure_restrict_injective h hD
  have hF := ringedFreeSections_restrict_injective_of_scalars (X := T X) (I := I) (H X) h hH
  intro a b hab
  apply (ev.mapIso E).toLinearEquiv.injective
  apply hF
  exact (PresheafOfModules.naturality_apply E.hom.val r a).symm.trans
    ((congrArg (E.hom.val.app (op V)) hab).trans (PresheafOfModules.naturality_apply E.hom.val r b))

#print axioms holomorphicStructure_restrict_injective
#print axioms analyticFiniteFree_restrict_injective

end
end MumfordUpstream.HolomorphicFreeModuleGenerators
