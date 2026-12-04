import MumfordUpstream.CubicAnalyticRelativeCharts
import MumfordUpstream.CubicAmbientPolePullback
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HomeomorphCohomology

/-! # Analytic function acyclicity in the actual ambient chart coordinates -/

namespace MumfordUpstream.CubicAnalyticRelativeIntersectionCohomology

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicAmbientTopology
open CubicAnalyticRelativeCech CubicAnalyticRelativeCharts CubicAnalyticRelativeFrame
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

private abbrev D (punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) :=
  normalizedDomain (punctures punctured s) (some p)

private abbrev V (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) :=
  chartPreimageOpen (b, p) (relativeAmbientIntersection b punctured s)

def normalizedToModel (p : Fin 5) : (NormalizedIndex (some p) → ℂ) ≃L[ℂ] AmbientModel :=
  (normalizedToPatch p).trans (modelToPatch p).symm

private theorem normalizedToModel_preimage (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5))
    (hp : p ∈ s) (y : NormalizedIndex (some p) → ℂ) :
    normalizedToModel p y ∈ V b punctured p s ↔ y ∈ D punctured p s := by
  have e : ambientChartParametrization (b, p) (normalizedToModel p y) = normalizedAmbientChart b p y := by
    unfold ambientChartParametrization normalizedAmbientChart normalizedToModel
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  change ambientChartParametrization (b, p) (normalizedToModel p y) ∈ relativeAmbientIntersection b punctured s ↔ _
  rw [e]
  change normalizedAmbientChart b p y ∈ (relativeAmbientIntersection b punctured s : Set CompactAmbient) ↔ _
  rw [← normalizedAmbientChart_image_intersection b punctured p s hp]
  constructor
  · rintro ⟨v, hv, ev⟩
    have hh : v = y := (normalizedAmbientChart_isOpenEmbedding b p).injective ev
    exact hh ▸ hv
  · intro hy
    exact ⟨y, hy, rfl⟩

def normalizedToModelOnIntersection (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    D punctured p s ≃ₜ V b punctured p s where
  toFun x := ⟨normalizedToModel p x.val, (normalizedToModel_preimage b punctured p s hp x.val).mpr x.property⟩
  invFun x := ⟨(normalizedToModel p).symm x.val, (normalizedToModel_preimage b punctured p s hp _).mp (by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact x.property)⟩
  left_inv x := Subtype.ext ((normalizedToModel p).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((normalizedToModel p).apply_symm_apply x.val)
  continuous_toFun := ((normalizedToModel p).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((normalizedToModel p).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem normalizedToModelOnIntersection_contMDiff (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    ContMDiff 𝓘(ℂ, (NormalizedIndex (some p) → ℂ)) 𝓘(ℂ, AmbientModel) ∞
      (normalizedToModelOnIntersection b punctured p s hp) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (normalizedToModel p).contDiff.contMDiff.comp contMDiff_subtype_val

theorem normalizedToModelOnIntersection_symm_contMDiff (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, (NormalizedIndex (some p) → ℂ)) ∞
      (normalizedToModelOnIntersection b punctured p s hp).symm := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (normalizedToModel p).symm.contDiff.contMDiff.comp contMDiff_subtype_val

/-- The genuine holomorphic function sheaf in the manuscript's coordinates
is acyclic on every finite affine chart intersection used for the pole sheaf. -/
theorem relativeModelIntersection_holomorphicFunctions_acyclic
    (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (DivisorClass.Chern.Holomorphic.Sheaves.holomorphicFunctionSheaf
      AmbientModel (V b punctured p s)) (n + 1)) := by
  let E := Holomorphic.HomeomorphCohomology.Dolbeault.holomorphicHomeomorphCohomologyEquiv
    (normalizedToModelOnIntersection b punctured p s hp)
    (normalizedToModelOnIntersection_contMDiff b punctured p s hp)
    (normalizedToModelOnIntersection_symm_contMDiff b punctured p s hp) (n + 1)
  let : Subsingleton (Sheaf.H.{0}
      (DivisorClass.Chern.Holomorphic.Sheaves.holomorphicFunctionSheaf
        (NormalizedIndex (some p) → ℂ) (D punctured p s)) (n + 1)) :=
    normalized_holomorphicFunctionSheaf_acyclic (punctures punctured s) (some p) n
  exact E.symm.injective.subsingleton

#print axioms relativeModelIntersection_holomorphicFunctions_acyclic

end

end MumfordUpstream.CubicAnalyticRelativeIntersectionCohomology
