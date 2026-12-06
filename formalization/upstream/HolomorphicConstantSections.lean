import MumfordUpstream.NativeHolomorphicSheafPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ZeroFunctions
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafSections
import OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

/-! Scalar constants enter the native holomorphic zero-forms by their
actual values on every open, compatibly with holomorphic pullback. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

def holomorphicConstantForm : ℂ →ₗ[ℂ] DeRhamComplex.forms E M 0 where
  toFun a := ZeroFunctions.holomorphicFunctionZeroForm ⟨fun _ => a,contMDiff_const⟩
  map_add' a b := by
    apply HolomorphicPullback.inclusion_injective 0
    rw [map_add]
    apply Algebra.SmoothManifoldForm.ext
    intro x
    ext v
    rfl
  map_smul' c a := by
    apply HolomorphicPullback.inclusion_injective 0
    rw [map_smul]
    apply Algebra.SmoothManifoldForm.ext
    intro x
    ext v
    rfl

theorem holomorphicConstantForm_apply (a : ℂ) (x : M) (v : Fin 0 → TangentSpace 𝓘(ℝ,E) x) :
    DeRhamComplex.inclusion E M 0 (holomorphicConstantForm a) x v = a := rfl

theorem holomorphicConstantForm_pullback (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (a : ℂ) :
    HolomorphicPullback.pullback f hf 0 (holomorphicConstantForm (E := F) (M := N) a) =
      holomorphicConstantForm (E := E) (M := M) a := by
  apply HolomorphicPullback.inclusion_injective 0
  rw [HolomorphicPullback.pullback_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  ext v
  rfl

private abbrev K (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] :=
  SheafComplex.sheafComplex E M

private abbrev sectionIso (U : Opens M) :=
  OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafSections.holomorphicSheafSectionIso E M U 0

def constantToHolomorphicZeroPresheaf :
    constantComplexPresheaf (TopCat.of M) ⟶ ((K E M).X 0).obj where
  app U := ModuleCat.ofHom ((sectionIso U.unop).hom.hom.comp
    (holomorphicConstantForm (E := E) (M := ↥U.unop)))
  naturality U V f := by
    let P := (Presheaf.presheafComplex E M).X 0
    let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) P
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality f))
      (holomorphicConstantForm (E := E) (M := ↥U.unop) a)
    change _ = ((K E M).X 0).obj.map f
      ((sectionIso U.unop).hom (holomorphicConstantForm a)) at h
    change (sectionIso V.unop).hom (holomorphicConstantForm a) =
      ((K E M).X 0).obj.map f
        ((sectionIso U.unop).hom (holomorphicConstantForm a))
    let g := Opens.inclusion (leOfHom f.unop)
    let hg := contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) (leOfHom f.unop)
    have hg' := holomorphicConstantForm_pullback g hg a
    exact (congrArg (fun s => (sectionIso V.unop).hom s) hg'.symm).trans h

#print axioms holomorphicConstantForm_pullback
#print axioms constantToHolomorphicZeroPresheaf

end
end MumfordUpstream.NativeHolomorphicSheafPullback
