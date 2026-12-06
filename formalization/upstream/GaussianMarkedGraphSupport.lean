import MumfordUpstream.ComplexPointPullback
import MumfordUpstream.GaussianMarkedCompactBettiTrace
import MumfordUpstream.SupportedPushforward

/-! The common compact graph respects the full marked boundary. A class
that descends on the marked open from a compact target class has the
normalized projected graph trace. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.Betti Mumford.Coniveau
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev U (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev P := gaussianCompactBettiProduct p hp
private abbrev j := gaussianCompactBettiOpen p hp
private abbrev boundaryP : Set (P p hp).analyticSpace := (range (schemeComplexPoints.map (j p hp)))ᶜ

/-- On the actual common graph it suffices that the difference of the two
compact pullbacks vanishes on the marked chart. Any remaining difference
is supported on the full marked boundary and is killed by the projector. -/
theorem projectedGaussianTrace_of_openLift {D W : Mumford.Betti.Variety}
    (b : D.toOver ⟶ (P p hp).toOver) (f : D.toOver ⟶ W.toOver)
    (u : U p ⟶ D.toOver) (v : V p ⟶ W.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (hB : IsPullback (𝟙 (U p).left) u.left (j p hp).left b.left)
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (hD : 5 + 5 = 2 * D.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
    (hP : 5 + 5 = 2 * (P p hp).complexDimension)
    (hb : ∀ α, pushforward b 5 5 5 hD hP (pullback b 5 α) = α)
    (hf : ∀ β, pushforward f 5 5 5 hD hW (pullback f 5 β) = (1536 : ℚ) • β)
    (proj adjoint : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing (P p hp) 5 5 hP (proj a) c = pairing (P p hp) 5 5 hP a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (α : (P p hp).rationalCohomology 5) (β : W.rationalCohomology 5)
    (he : subspaceCohomologyRestriction Q (TopCat.of D.analyticSpace)
      (range (schemeComplexPoints.map u)) 5 (pullback b 5 α - pullback f 5 β) = 0) :
    proj (pushforward b 5 5 5 hD hP
      (pullback f 5 (pushforward f 5 5 5 hD hW (pullback b 5 α)))) = (1536 : ℚ) • proj α := by
  let R : Set D.analyticSpace := (range (schemeComplexPoints.map u))ᶜ
  let T : Set W.analyticSpace := (range (schemeComplexPoints.map v))ᶜ
  let Z := boundaryP p hp
  have hR : IsClosed R := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isOpen_range.isClosed_compl
  have hT : IsClosed T := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v).isOpen_range.isClosed_compl
  let : IsOpenImmersion (j p hp).left := by
    change IsOpenImmersion ((gaussianOrderedAffineChartOpen p hp).left ≫
      (gaussianCompactBettiProductIso p hp).inv.left)
    infer_instance
  have hZ : IsClosed Z := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (j p hp)).isOpen_range.isClosed_compl
  have hRC : R = (pointsMap f) ⁻¹' T := by
    change (range (schemeComplexPoints.map u))ᶜ =
      schemeComplexPoints.map f ⁻¹' (range (schemeComplexPoints.map v))ᶜ
    rw [complexPoint_range_eq_preimage_of_pullback _ _ _ _ hF, preimage_compl]
  have hZC : R = (pointsMap b) ⁻¹' Z := by
    change (range (schemeComplexPoints.map u))ᶜ =
      schemeComplexPoints.map b ⁻¹' (range (schemeComplexPoints.map (j p hp)))ᶜ
    rw [complexPoint_range_eq_preimage_of_pullback (𝟙 _) u (j p hp) b hB, preimage_compl]
  have kill (x : (P p hp).rationalCohomology 5) (hx : x ∈ supportedCohomology (P p hp) Z 5) :
      proj x = 0 := by
    apply gaussianCompactProjected_eq_zero_of_openRestriction p hp hP proj adjoint hAdj hIm
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker] at hx
    have hh : Zᶜ = range (schemeComplexPoints.map (j p hp)) := compl_compl _
    change subspaceCohomologyRestriction Q (TopCat.of (P p hp).analyticSpace) Zᶜ 5 x = 0 at hx
    rw [hh] at hx
    exact hx
  let e := pullback b 5 α - pullback f 5 β
  have heR : e ∈ supportedCohomology D R 5 := by
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker]
    have hh : Rᶜ = range (schemeComplexPoints.map u) := compl_compl _
    change subspaceCohomologyRestriction Q (TopCat.of D.analyticSpace) Rᶜ 5 e = 0
    rw [hh]
    exact he
  have push_b (x : D.rationalCohomology 5) (hx : x ∈ supportedCohomology D R 5) :
      proj (pushforward b 5 5 5 hD hP x) = 0 :=
    kill _ (pushforward_transports_supportedCohomology b 5 hD hP hR hZ (fun _ hx => hZC.le hx) hx)
  have heW : pushforward f 5 5 5 hD hW e ∈ supportedCohomology W T 5 :=
    pushforward_transports_supportedCohomology f 5 hD hW hR hT (fun _ hx => hRC.le hx) heR
  have hreturn : pullback f 5 (pushforward f 5 5 5 hD hW e) ∈ supportedCohomology D R 5 :=
    pullback_mem_supportedCohomology f hRC.symm.le 5 heW
  have h0 : proj (pushforward b 5 5 5 hD hP (pullback f 5 β)) = proj α := by
    have hh := push_b e heR
    dsimp only [e] at hh
    rw [map_sub, map_sub, hb, sub_eq_zero] at hh
    exact hh.symm
  have h1 := push_b _ hreturn
  dsimp only [e] at h1
  rw [map_sub, map_sub, map_sub, map_sub, sub_eq_zero, hf, map_smul, map_smul, map_smul, h0] at h1
  exact h1

#print axioms projectedGaussianTrace_of_openLift

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
