import MumfordUpstream.GaussianCompactSignedQuotient

/-! The actual compact quotient involution gives a genuinely odd lift
without changing the normalized projected trace on the marked product. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (supportedCohomology supportedCohomology_eq_ker)
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev S (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev T (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n
private abbrev points {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev P := gaussianCompactBettiProduct

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

private theorem pull_id (X : TopCat.{0}) (n : ℕ) (a : H X n) : pull (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q X n) a

/-- The odd part for the algebraic automorphism of the compact quotient. -/
def gaussianCompactOddPart {W : Variety} (r : W.toOver ⟶ W.toOver) (n : ℕ)
    (β : W.rationalCohomology n) : W.rationalCohomology n :=
  (1 / 2 : ℚ) • (β - pullback r n β)

theorem gaussianCompactOddPart_odd {W : Variety} (r : W.toOver ⟶ W.toOver) (hr : r ≫ r = 𝟙 _)
    (n : ℕ) (β : W.rationalCohomology n) :
    pullback r n (gaussianCompactOddPart r n β) = -gaussianCompactOddPart r n β := by
  have hSquare : pullback r n (pullback r n β) = β := by
    change pull (points r) n (pull (points r) n β) = β
    rw [pull_comp, ← schemeComplexPointsFunctor.map_comp, hr, schemeComplexPointsFunctor.map_id, pull_id]
  unfold gaussianCompactOddPart
  rw [map_smul, map_sub, hSquare, ← smul_neg, neg_sub]

/-- Averaging a compact lift does not change its odd restriction to the
marked quotient open, using the actual algebraic sign square. -/
theorem gaussianCompactOddPart_restrict (p : IncidenceIndex → ℂ) {W : Variety}
    (r : W.toOver ⟶ W.toOver) (v : T p ⟶ W.toOver)
    (hv : v ≫ r = gaussianWeierstrassOddOpen p ≫ v) (n : ℕ) (β : W.rationalCohomology n)
    (hOdd : pull (points (gaussianWeierstrassOddOpen p)) n (pull (points v) n β) = -pull (points v) n β) :
    pull (points v) n (gaussianCompactOddPart r n β) = pull (points v) n β := by
  have h : pull (points v) n (pullback r n β) = -pull (points v) n β := by
    change pull (points v) n (pull (points r) n β) = _
    rw [pull_comp, ← schemeComplexPointsFunctor.map_comp, hv, schemeComplexPointsFunctor.map_comp, ← pull_comp]
    exact hOdd
  change (pull (points v) n).hom ((1 / 2 : ℚ) • (β - pullback r n β)) = _
  rw [map_smul, map_sub, h, sub_neg_eq_add, ← two_smul ℚ, smul_smul]
  norm_num

/-- The projected proper pushforward kills classes zero on the actual
ordered open of the common graph. -/
theorem gaussianProjectedPushforward_kills_openKernel
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {D : Variety}
    (b : D.toOver ⟶ (P p hp).toOver) (u : S p ⟶ D.toOver) [IsOpenImmersion u.left]
    (hB : IsPullback (𝟙 (S p).left) u.left (gaussianCompactBettiOpen p hp).left b.left)
    (hD : 5 + 5 = 2 * D.complexDimension) (hP : 5 + 5 = 2 * (P p hp).complexDimension)
    (proj adjoint : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing (P p hp) 5 5 hP (proj a) c = pairing (P p hp) 5 5 hP a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (x : D.rationalCohomology 5) (hx : pull (points u) 5 x = 0) :
    proj (pushforward b 5 5 5 hD hP x) = 0 := by
  let j := gaussianCompactBettiOpen p hp
  let U : Opens (schemeComplexPointsFunctor.obj D.toOver) :=
    ⟨range (points u), (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isOpen_range⟩
  let Z : Set (P p hp).analyticSpace := (range (points j))ᶜ
  let E : Set D.analyticSpace := (range (points u))ᶜ
  let e : schemeComplexPointsFunctor.obj (S p) ≅ TopCat.of U :=
    TopCat.isoOfHomeo (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isEmbedding.toHomeomorph
  have he : e.hom ≫ U.inclusion' = points u := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    rfl
  have hu : pull U.inclusion' 5 x = 0 := by
    have h := congrArg (pull e.inv 5) hx
    change pull e.inv 5 (pull (points u) 5 x) = (pull e.inv 5).hom 0 at h
    rwa [← he, pull_comp, ← Category.assoc, e.inv_hom_id, Category.id_comp, map_zero] at h
  have hxE : x ∈ supportedCohomology D E 5 := by
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker]
    change subspaceCohomologyRestriction Q (TopCat.of D.analyticSpace) ((range (points u))ᶜ)ᶜ 5 x = 0
    rw [compl_compl]
    exact hu
  have hbi : E = pointsMap b ⁻¹' Z := by
    change (range (schemeComplexPoints.map u))ᶜ =
      schemeComplexPoints.map b ⁻¹' (range (schemeComplexPoints.map j))ᶜ
    rw [complexPoint_range_eq_preimage_of_pullback (𝟙 _) u j b hB, preimage_compl]
  let : IsOpenImmersion j.left := by
    change IsOpenImmersion ((gaussianOrderedAffineChartOpen p hp).left ≫
      (gaussianCompactBettiProductIso p hp).inv.left)
    infer_instance
  have hZ : IsClosed Z :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range.isClosed_compl
  have hE : IsClosed E :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isOpen_range.isClosed_compl
  have hxZ := Mumford.Coniveau.pushforward_transports_supportedCohomology b 5 hD hP
    hE hZ (fun _ h => hbi.le h) hxE
  apply gaussianCompactProjected_eq_zero_of_openRestriction p hp hP proj adjoint hAdj hIm
  rw [supportedCohomology_eq_ker, LinearMap.mem_ker] at hxZ
  change subspaceCohomologyRestriction Q (TopCat.of (P p hp).analyticSpace)
    ((range (points j))ᶜ)ᶜ 5 (pushforward b 5 5 5 hD hP x) = 0 at hxZ
  rwa [compl_compl] at hxZ

#print axioms gaussianCompactOddPart_odd
#print axioms gaussianCompactOddPart_restrict
#print axioms gaussianProjectedPushforward_kills_openKernel

/-- The normalized compact trace may be computed with a class that is odd
on the compact quotient itself. -/
theorem gaussianProjectedTrace_has_compactOddQuotient_lift
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {D W : Variety}
    (b : D.toOver ⟶ (P p hp).toOver) (f : D.toOver ⟶ W.toOver)
    (u : S p ⟶ D.toOver) (v : T p ⟶ W.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (hB : IsPullback (𝟙 (S p).left) u.left (gaussianCompactBettiOpen p hp).left b.left)
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (r : W.toOver ⟶ W.toOver) (hr : r ≫ r = 𝟙 _)
    (hv : v ≫ r = gaussianWeierstrassOddOpen p ≫ v)
    (hpF : IsProper f.left)
    (hη : f.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hdeg : f.left.residueDegree (genericPoint D.carrier) = 1536)
    (hD : 5 + 5 = 2 * D.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
    (hP : 5 + 5 = 2 * (P p hp).complexDimension)
    (hb : ∀ α, pushforward b 5 5 5 hD hP (pullback b 5 α) = α)
    (proj adjoint : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing (P p hp) 5 5 hP (proj a) c = pairing (P p hp) 5 5 hP a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (α : (P p hp).rationalCohomology 5)
    (ha : ∀ g : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p g)) 5
      (pull (points (gaussianCompactBettiOpen p hp)) 5 α) =
      pull (points (gaussianCompactBettiOpen p hp)) 5 α)
    (hOdd : pull (gaussianOrderedSign p) 5 (pull (points (gaussianCompactBettiOpen p hp)) 5 α) =
      -pull (points (gaussianCompactBettiOpen p hp)) 5 α) :
    ∃ β : W.rationalCohomology 5, pullback r 5 β = -β ∧
      proj (pushforward b 5 5 5 hD hP (pullback f 5 β)) = proj α := by
  have hC : u ≫ b = gaussianCompactBettiOpen p hp := by
    apply Over.OverMorphism.ext
    exact hB.w.symm.trans (Category.id_comp _)
  have hF₀ : u ≫ f = gaussianWeierstrassOpenMap p ≫ v :=
    Over.OverMorphism.ext hF.w.symm
  have he : pull (points u) 5 (pullback b 5 α) =
      pull (points (gaussianCompactBettiOpen p hp)) 5 α := by
    change pull (points u) 5 (pull (points b) 5 α) = _
    rw [pull_comp, ← schemeComplexPointsFunctor.map_comp, hC]
  let β := (1536 : ℚ)⁻¹ • pushforward f 5 5 5 hD hW (pullback b 5 α)
  let γ := gaussianCompactOddPart r 5 β
  have hn := compactGaussianLift_of_invariant p hp f u v hF hpF hη hdeg 5 5 hD hW
    (pullback b 5 α) (fun g => by simpa only [he] using ha g)
  have hβ := compactGaussianLift_quotient_restriction_odd p hp f u v hF hpF hη hdeg
    5 5 hD hW (pullback b 5 α) (fun g => by simpa only [he] using ha g)
    (by simpa only [he] using hOdd)
  have hγ : pull (points v) 5 γ = pull (points v) 5 β :=
    gaussianCompactOddPart_restrict p r v hv 5 β hβ
  have hQ (z : W.rationalCohomology 5) :
      pull (points u) 5 (pullback f 5 z) =
        pull (gaussianWeierstrassTopMap p) 5 (pull (points v) 5 z) := by
    change pull (points u) 5 (pull (points f) 5 z) =
      pull (points (gaussianWeierstrassOpenMap p)) 5 (pull (points v) 5 z)
    rw [pull_comp, pull_comp, ← schemeComplexPointsFunctor.map_comp, ← schemeComplexPointsFunctor.map_comp, hF₀]
  have hγU : pull (points u) 5 (pullback f 5 γ) = pull (points u) 5 (pullback b 5 α) := by
    rw [hQ, hγ, ← hQ]
    exact hn
  have hDiff : pull (points u) 5 (pullback b 5 α - pullback f 5 γ) = 0 := by
    change (pull (points u) 5).hom (pullback b 5 α - pullback f 5 γ) = 0
    rw [map_sub, hγU, sub_self]
  have hKill := gaussianProjectedPushforward_kills_openKernel p hp b u hB hD hP
    proj adjoint hAdj hIm _ hDiff
  rw [map_sub, map_sub, hb, sub_eq_zero] at hKill
  exact ⟨γ,gaussianCompactOddPart_odd r hr 5 β,hKill.symm⟩

#print axioms gaussianProjectedTrace_has_compactOddQuotient_lift

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
