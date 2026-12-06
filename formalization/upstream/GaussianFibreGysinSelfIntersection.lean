import MumfordUpstream.FibreGysinSelfIntersection
import MumfordUpstream.GaussianAnalyticCompactFibre
import MumfordUpstream.ProjectiveCurveSNCProductCharts
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-! Vanishing of fibre self-intersection on the compact Gaussian family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Filter Polynomial Set TopologicalSpace
open Mumford.Cubic Mumford.Betti Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private abbrev B := compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := (Opens.toTopCat (schemeComplexPointsFunctor.obj B)).obj
  (gaussianPrincipalAnalyticParameter g)

private theorem exists_other_point_of_openEmbedding {A : Type*} [TopologicalSpace A]
    (c : A → ℂ) (hc : Topology.IsOpenEmbedding c) {U : Set A} (hU : IsOpen U)
    (u : U) : ∃ v : U, v ≠ u := by
  have hI : IsOpen (c '' U) := hc.isOpenMap _ hU
  have hmem : c u.val ∈ c '' U := ⟨u.val, u.property, rfl⟩
  have hAcc : AccPt (c u.val) (𝓟 (c '' U)) := hI.preperfect (c u.val) hmem
  obtain ⟨w, hw, hne⟩ := accPt_iff_nhds.mp hAcc Set.univ Filter.univ_mem
  obtain ⟨v, hv, he⟩ := hw.2
  refine ⟨⟨v, hv⟩, fun hs => hne (he.symm.trans ?_)⟩
  exact congrArg (fun y : U => c y.val) hs

private theorem gaussianPrincipalOpen_exists_other_point (g : ℂ[X]) (U : Opens (S g))
    (u : U) : ∃ v : U, v ≠ u := by
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver g)
  let e : S g ≃ₜ {z : ℂ // g.eval z ≠ 0} :=
    h.isEmbedding.toHomeomorph.symm.trans (gaussianPrincipalParameterHomeomorph g)
  let c : S g → ℂ := Subtype.val ∘ e
  have hOpen : IsOpen {z : ℂ | g.eval z ≠ 0} := isOpen_ne_fun g.continuous continuous_const
  have hc : Topology.IsOpenEmbedding c := hOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  exact exists_other_point_of_openEmbedding c hc U.isOpen u

/-- A Gysin class from the marked compact fourfold restricts to zero on
that fourfold, using the actual product charts on the smooth open. -/
theorem gaussianFibre_pullback_pushforward_eq_zero {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hChart : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (s : schemeComplexPoints B) (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (p₀ q n : ℕ) (hF : p₀ + n = 2 * F.complexDimension) (hW : q + n = 2 * Y.W.complexDimension)
    (a : F.rationalCohomology p₀) :
    let j := e.hom ≫ complexFibreProjection Y.parameter s
    pullback j q (pushforward j p₀ q n hF hW a) = 0 := by
  intro j
  let f := gaussianPrincipalRestrictedMap Y g
  let u : S g := ⟨s, nativeFibreParameter_mem_principal g s hs⟩
  obtain ⟨U, hu, _, _, hC⟩ := hChart u ⊤ (by trivial)
  obtain ⟨C⟩ := hC u hu
  obtain ⟨v, hv⟩ := gaussianPrincipalOpen_exists_other_point g U ⟨u, hu⟩
  let k := (gaussianPrincipalTotalOpen Y g).inclusion'
  let E : TopCat.of F.analyticSpace ≅ fiberSpace f u :=
    TopCat.isoOfHomeo (gaussianCompactFibreHomeomorph Y g s hs F e)
  have hE : pointsMap j = E.hom ≫ fiberToOpen f u U hu ≫ ((Opens.map f).obj U).inclusion' ≫ k := by
    rw [← gaussianCompactFibreHomeomorph_inclusion Y g s hs F e]
    have h := show fiberToOpen f u U hu ≫ ((Opens.map f).obj U).inclusion' = fiberInclusion f u by
      ext z
      rfl
    rw [← Category.assoc (fiberToOpen f u U hu), h]
  exact pullback_pushforward_eq_zero_of_productChart j k Subtype.val_injective f u U hu C E v hv
    hE p₀ q n hF hW a

#print axioms gaussianFibre_pullback_pushforward_eq_zero

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
