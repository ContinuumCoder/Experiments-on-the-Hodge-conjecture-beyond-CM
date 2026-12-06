import Mumford.AnalyticComplementPathConnected
import MumfordUpstream.ProjectiveAnalyticConnected
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeManifold
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.AffinePointSpectrum
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! On a smooth integral projective complex variety, the analytification
of a nonempty algebraic open is path connected. -/

namespace MumfordUpstream.SmoothProjectiveOpenPaths

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open Mumford.AnalyticComplementPathConnected
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem smoothProjectiveAnalyticOpen_pathConnected (P : IntegralProjectiveVariety)
    (V : P.carrier.Opens) (hV : Nonempty (schemeAnalyticOpen P.toOver V)) :
    PathConnectedSpace (schemeAnalyticOpen P.toOver V) := by
  let X := P.toOver
  let _ : IsIntegral X.left := P.property
  let M := schemeComplexPoints X
  let N := (schemeAnalyticOpen X V : Set M)
  let E := Fin (Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom) → ℂ
  let _ : Smooth X.hom := P.presentation.smooth
  let _ : PathConnectedSpace M := Mumford.integralProjective_analyticPathConnected P
  have hZ : Nᶜ ≠ univ := by
    intro h
    obtain ⟨x⟩ := hV
    exact (show x.val ∈ Nᶜ from h.symm ▸ mem_univ x.val) x.property
  have hPath := @isPathConnected_compl_of_local_equations M E _ _ _ inferInstance Nᶜ hZ (by
    intro x
    obtain ⟨c, hc, hx⟩ := IntrinsicSmoothSchemeManifold.exists_schemeRegularChart X x
    obtain ⟨U, hU, e, he, rfl⟩ := hc
    let A := schemeComplexPoints.affineOpenAlgebra X U
    let j := schemeComplexPoints.affineOpenSchemeMap X U hU
    let Z : Set (PrimeSpectrum A) := j.left ⁻¹' (V : Set P.carrier)ᶜ
    have hcZ : IsClosed Z := V.isOpen.isClosed_compl.preimage j.left.continuous
    let J := PrimeSpectrum.vanishingIdeal Z
    let value (a : A) (w : E) : ℂ := e.symm w a
    let g : Set (E → ℂ) := value '' (J : Set A)
    refine ⟨SmoothSchemeManifold.affineChartOnScheme A j e, hx, g, ?_, ?_⟩
    · rintro _ ⟨a, _ha, rfl⟩ w hw
      change w ∈ e.target at hw
      exact ((he.1 a).contDiffAt (e.open_target.mem_nhds hw)).analyticAt
    · intro w hw
      rw [SmoothSchemeManifold.affineChartOnScheme_symm_apply]
      change (schemeComplexPoints.underlying (schemeComplexPoints.affinePointMap A j (e.symm w)) ∉ V) ↔ _
      rw [schemeComplexPoints.underlying_affinePointMap]
      change affineComplexPoints.toPrimeSpectrum (e.symm w) ∈ Z ↔ _
      have hLocus : PrimeSpectrum.zeroLocus (J : Set A) = Z :=
        (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z).trans hcZ.closure_eq
      rw [← hLocus]
      change affineComplexPoints.toPrimeSpectrum (e.symm w) ∈
        PrimeSpectrum.zeroLocus (J : Set A) ↔ _
      have hPoint := congrArg (fun S : Set (affineComplexPoints A) => e.symm w ∈ S)
        (affineComplexPoints.toPrimeSpectrum_preimage_zeroLocus (A := A) (J : Set A))
      refine (Iff.of_eq hPoint).trans ?_
      constructor
      · rintro h _ ⟨a, ha, rfl⟩
        exact h a ha
      · intro h a ha
        exact h (value a) ⟨a,ha,rfl⟩)
  exact isPathConnected_iff_pathConnectedSpace.mp (by simpa only [compl_compl] using hPath)

#print axioms smoothProjectiveAnalyticOpen_pathConnected

end

end MumfordUpstream.SmoothProjectiveOpenPaths
