import MumfordUpstream.NativeNormalResidueOpenRestriction
import OAI.Analysis.DifferentialForms.Manifold.LocallyConstant

/-! Reading a form in a fixed holomorphic chart commutes with
restriction of its section and with evaluation of a scalar factor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open TopologicalSpace
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E F M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

variable (Q : OpenPartialHomeomorph M F)
  (hQ : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ Q.symm Q.target)

private abbrev V₀ (V : Opens M) := ChartEquiv.chartImageOpen Q V
private abbrev mapV (V : Opens M) := OAI.Analysis.DifferentialForms.Manifold.LocallyConstant.chartInverseToOpen Q V

include hQ in
theorem holomorphicChartInverseToOpen_contMDiff (V : Opens M) :
    ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ (mapV Q V) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro x
  let hS : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (Subtype.val : V₀ Q V → F) := contMDiff_subtype_val
  exact (hQ.contMDiffAt (Q.open_target.mem_nhds x.property.1)).comp x (hS x)

private abbrev hV := holomorphicChartInverseToOpen_contMDiff Q hQ
private def chartReadoutPoint (V : Opens M) (x : M) (hx : x ∈ V) (hS : x ∈ Q.source) : V₀ Q V :=
  ⟨Q x, ChartEquiv.mem_chartImageOpen Q V hS hx⟩

def holomorphicChartPointReadout (V : Opens M) (n : ℕ) (x : M) (hx : x ∈ V)
    (hS : x ∈ Q.source) (v : Fin n → F) :
    DeRhamComplex.forms E V n →+ ℂ :=
  let y := chartReadoutPoint Q V x hx hS
  (holomorphicFormPointEvaluation n y (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))).comp
    (HolomorphicPullback.pullback (mapV Q V) (hV Q hQ V) n).toAddMonoidHom

theorem holomorphicChartPointReadout_smul (V : Opens M) (n : ℕ) (x : M) (hx : x ∈ V)
    (hS : x ∈ Q.source) (v : Fin n → F)
    (g : C^∞⟮𝓘(ℂ,E), V; 𝓘(ℂ), ℂ⟯) (a : DeRhamComplex.forms E V n) :
    holomorphicChartPointReadout Q hQ V n x hx hS v (g • a) =
      g ⟨x,hx⟩ * holomorphicChartPointReadout Q hQ V n x hx hS v a := by
  let y := chartReadoutPoint Q V x hx hS
  let b := holomorphicFormPointEvaluation n y (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
  let r := HolomorphicPullback.pullback (mapV Q V) (hV Q hQ V) n
  change b (r (g • a)) = g ⟨x,hx⟩ * b (r a)
  have h₀ := ManifoldHolomorphicModules.pullback_function_smul (mapV Q V) (hV Q hQ V) n g a
  have h₁ := holomorphicFormPointEvaluation_smul n y
    (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
    (g.comp ⟨mapV Q V,hV Q hQ V⟩) (r a)
  have h₂ : g.comp ⟨mapV Q V,hV Q hQ V⟩ y = g ⟨x,hx⟩ :=
    congrArg g (Subtype.ext (Q.left_inv hS))
  exact (congrArg b h₀).trans (h₁.trans (congrArg (· * b (r a)) h₂))

variable [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

theorem holomorphicChartPointReadout_restrict {U V : Opens M} (k : U ≤ V)
    (n : ℕ) (x : M) (hx : x ∈ U) (hS : x ∈ Q.source) (v : Fin n → F)
    (a : DeRhamComplex.forms E V n) :
    holomorphicChartPointReadout Q hQ U n x hx hS v
      (HolomorphicPullback.pullback (Opens.inclusion k)
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) k) n a) =
      holomorphicChartPointReadout Q hQ V n x (k hx) hS v a := by
  let k' : V₀ Q U ≤ V₀ Q V := fun _ hz => ⟨hz.1,k hz.2⟩
  let f := mapV Q U
  let g := mapV Q V
  let hf := hV Q hQ U
  let hg := hV Q hQ V
  let u := Opens.inclusion k
  let p := Opens.inclusion k'
  let hu := contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) k
  let hp := contMDiff_inclusion (I := 𝓘(ℂ,F)) (n := ∞) k'
  let r := HolomorphicPullback.pullback g hg n a
  let y := chartReadoutPoint Q U x hx hS
  have hfg : HolomorphicPullback.pullback f hf n (HolomorphicPullback.pullback u hu n a) =
      HolomorphicPullback.pullback p hp n r := by
    rw [← HolomorphicPullback.pullback_comp f hf u hu,
      ← HolomorphicPullback.pullback_comp p hp g hg]
    rfl
  change holomorphicFormPointEvaluation n y
    (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
    (HolomorphicPullback.pullback f hf n (HolomorphicPullback.pullback u hu n a)) = _
  rw [hfg]
  exact holomorphicModelPointEvaluation_restrict k' n r y v

#print axioms holomorphicChartPointReadout_smul
#print axioms holomorphicChartPointReadout_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
