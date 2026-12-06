import MumfordUpstream.AnalyticAffineCartierNumeratorKernel

/-! Sections of the actual analytified Cartier term are identified
with the kernel of ordinary holomorphic restriction on every open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open KaehlerDifferential Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A)
  [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]
  [IsIntegral (affineOver (hypersurfaceRing g)).left] [Smooth (affineOver (hypersurfaceRing g)).hom]
  {ι : Type} [Fintype ι] [LinearOrder ι]

private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (affineOver A)

local instance evaluationPreservesZero (V : Opens (schemeComplexPoints (affineOver A))) :
    (SheafOfModules.evaluation.{0} (H A) (op V)).PreservesZeroMorphisms := ⟨by intros; rfl⟩

theorem affineAnalyticCartierNumerator_sections_exact (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : D ℂ A g = b i)
    (V : Opens (schemeComplexPoints (affineOver A))) :
    ((affineAnalyticNumeratorRestriction A g b i q hg hNormal).map
      (SheafOfModules.evaluation (H A) (op V))).Exact := by
  let T := affineAnalyticNumeratorRestriction A g b i q hg hNormal
  let F := SheafOfModules.evaluation (H A) (op V)
  let : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  have hT := affineAnalyticNumeratorRestriction_shortExact A g b i q hg hNormal
  exact hT.exact.map_of_mono_of_preservesKernel F hT.mono_f inferInstance

theorem affineAnalyticCartierNumerator_sections_injective (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : D ℂ A g = b i)
    (V : Opens (schemeComplexPoints (affineOver A))) :
    Function.Injective ((affineAnalyticCartierNumerator A g q hg).val.app (op V)) := by
  let T := affineAnalyticNumeratorRestriction A g b i q hg hNormal
  let F := SheafOfModules.evaluation (H A) (op V)
  let : Mono T.f := (affineAnalyticNumeratorRestriction_shortExact A g b i q hg hNormal).mono_f
  exact (ModuleCat.mono_iff_injective (F.map T.f)).mp inferInstance

theorem exists_affineAnalyticCartierNumerator_section (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : D ℂ A g = b i)
    (V : Opens (schemeComplexPoints (affineOver A)))
    (w : (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (affineOver A) q).val.obj (op V))
    (h : (affineAnalyticHypersurfaceRestriction A g q).val.app (op V) w = 0) :
    ∃ d, (affineAnalyticCartierNumerator A g q hg).val.app (op V) d = w := by
  let T := affineAnalyticNumeratorRestriction A g b i q hg hNormal
  let F := SheafOfModules.evaluation (H A) (op V)
  let : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let S := T.map F
  have hS : S.Exact := affineAnalyticCartierNumerator_sections_exact A g b i q hg hNormal V
  have hR := (S.moduleCat_exact_iff_range_eq_ker).mp hS
  have hker : w ∈ LinearMap.ker S.g.hom := h
  have hmem : w ∈ LinearMap.range S.f.hom := hR.symm ▸ hker
  obtain ⟨a,ha⟩ := hmem
  exact ⟨a,ha⟩

#print axioms affineAnalyticCartierNumerator_sections_injective
#print axioms exists_affineAnalyticCartierNumerator_section

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
