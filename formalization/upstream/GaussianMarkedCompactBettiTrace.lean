import MumfordUpstream.GaussianWeierstrassMarkedResolution
import MumfordUpstream.GaussianCompactProjectedBoundary
import OAI.AlgebraicGeometry.Cycles.Functoriality.BirationalDegree

/-! The same graph has degree one on the compact ordered product and
degree 1536 on the compact Weierstrass model, with both affine identifications. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev U (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev P := gaussianCompactBettiProduct p hp

/-- The degree-one and degree-1536 push-pull identities hold on a
common graph over the chosen compact model of the marked quotient. -/
theorem exists_gaussianMarkedCompactBettiTrace_over
    (W : Variety) (π : W.toOver ⟶ gaussianWeierstrassProjective p) (v : V p ⟶ W.toOver)
    (hπ : IsProper π.left) (hv : IsOpenImmersion v.left)
    (h : v ≫ π = gaussianWeierstrassProjectiveOpen p)
    (hTarget : IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left) :
    ∃ (D : Variety) (b : D.toOver ⟶ (P p hp).toOver) (f : D.toOver ⟶ W.toOver)
      (u : U p ⟶ D.toOver),
      IsProper b.left ∧ IsProper f.left ∧ IsOpenImmersion u.left ∧
      u ≫ b = gaussianCompactBettiOpen p hp ∧ u ≫ f = gaussianWeierstrassOpenMap p ≫ v ∧
      IsPullback (𝟙 (U p).left) u.left (gaussianCompactBettiOpen p hp).left b.left ∧
      IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left ∧
      f.left (genericPoint D.carrier) = genericPoint W.carrier ∧
      b.left.residueDegree (genericPoint D.carrier) = 1 ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 ∧
      ∃ (hD : 5 + 5 = 2 * D.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
        (hP : 5 + 5 = 2 * (P p hp).complexDimension),
      (∀ α : (P p hp).rationalCohomology 5, pushforward b 5 5 5 hD hP (pullback b 5 α) = α) ∧
      ∀ β : W.rationalCohomology 5, pushforward f 5 5 5 hD hW (pullback f 5 β) = (1536 : ℚ) • β := by
  obtain ⟨D,f,a,u,hf,ha,hu,huf,hua,hRight,hLeft,hfGen,hfDeg,hq⟩ :=
    exists_gaussianMarkedResolvedComparison_over p hp W π v hπ hv h hTarget
  let e := gaussianCompactBettiProductIso p hp
  let b := a ≫ e.inv
  let j := gaussianCompactBettiOpen p hp
  let : IsProper a.left := ha
  let : IsIso e.inv.left := inferInstance
  let : IsOpenImmersion u.left := hu
  let : IsIntegral (U p).left := gaussianOrderedAffine_isIntegral p hp
  let : IsIntegral D.toOver.left := inferInstanceAs (IsIntegral D.carrier)
  let : IsIntegral (P p hp).carrier := (P p hp).property
  let : IsIntegral (P p hp).toOver.left := (P p hp).property
  have hb : IsProper b.left := by
    change IsProper (a.left ≫ e.inv.left)
    infer_instance
  have hub : u ≫ b = j := by
    rw [show b = a ≫ e.inv from rfl, ← Category.assoc, hua]
    rfl
  let : IsOpenImmersion j.left := by
    change IsOpenImmersion ((gaussianOrderedAffineChartOpen p hp).left ≫ e.inv.left)
    infer_instance
  have hB : IsPullback (𝟙 (U p).left) u.left j.left b.left := by
    let i := (gaussianOrderedAffineChartOpen p hp).left
    have hIso : IsPullback (𝟙 (U p).left) i (i ≫ e.inv.left) e.inv.left :=
      IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans rfl⟩
    simpa only [Category.id_comp, j, gaussianCompactBettiOpen, b, Over.comp_left] using
      hLeft.paste_horiz hIso
  have hleft := congrArg Over.Hom.left hub
  have hbGen : b.left (genericPoint D.carrier) = genericPoint (P p hp).carrier := by
    have he := congrArg (fun h : (U p).left ⟶ (P p hp).carrier => h (genericPoint (U p).left)) hleft
    change b.left (u.left (genericPoint (U p).left)) = j.left (genericPoint (U p).left) at he
    rw [genericPoint_eq_of_isOpenImmersion u.left, genericPoint_eq_of_isOpenImmersion j.left] at he
    exact he
  have hbDeg : b.left.residueDegree (genericPoint D.carrier) = 1 := by
    have he := congrArg (fun h : (U p).left ⟶ (P p hp).carrier => h.residueDegree (genericPoint (U p).left)) hleft
    change (u.left ≫ b.left).residueDegree (genericPoint (U p).left) =
      j.left.residueDegree (genericPoint (U p).left) at he
    rw [ResidueDegree.Construction.residueDegree_pre_immersion, genericPoint_eq_of_isOpenImmersion u.left] at he
    exact he.trans (BirationalDegree.Construction.residueDegree_eq_one_of_immersion _ _)
  have hpDim : (P p hp).complexDimension = 5 := gaussianCompactBettiProduct_dimension p hp
  have hdDim : D.complexDimension = 5 :=
    (equal_complexDimension_of_degree b hbGen (by rw [hbDeg]; decide)).trans hpDim
  have hwDim : W.complexDimension = 5 :=
    (equal_complexDimension_of_degree f hfGen (by rw [hfDeg]; decide)).symm.trans hdDim
  refine ⟨D,b,f,u,hb,hf,hu,hub,huf,hB,hRight,hfGen,hbDeg,hfDeg,
    by rw [hdDim], by rw [hwDim], by rw [hpDim], ?_, hq _ _ _ _⟩
  intro α
  rw [pushforward_pullback_of_genericPoint b hb hbGen 5 5 _ _, hbDeg]
  exact one_smul ℚ α

/-- The resolution and quotient degrees are computed for one common
graph, with the original five-factor domain and its whole marked open. -/
theorem exists_gaussianMarkedCompactBettiTrace :
    ∃ (D W : Variety) (b : D.toOver ⟶ (P p hp).toOver) (f : D.toOver ⟶ W.toOver)
      (π : W.toOver ⟶ gaussianWeierstrassProjective p)
      (u : U p ⟶ D.toOver) (v : V p ⟶ W.toOver),
      IsProper b.left ∧ IsProper f.left ∧ IsProper π.left ∧ IsOpenImmersion u.left ∧ IsOpenImmersion v.left ∧
      v ≫ π = gaussianWeierstrassProjectiveOpen p ∧
      u ≫ b = gaussianCompactBettiOpen p hp ∧ u ≫ f = gaussianWeierstrassOpenMap p ≫ v ∧
      IsPullback (𝟙 (U p).left) u.left (gaussianCompactBettiOpen p hp).left b.left ∧
      IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left ∧
      IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left ∧
      f.left (genericPoint D.carrier) = genericPoint W.carrier ∧
      b.left.residueDegree (genericPoint D.carrier) = 1 ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 ∧
      ∃ (hD : 5 + 5 = 2 * D.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
        (hP : 5 + 5 = 2 * (P p hp).complexDimension),
      (∀ α : (P p hp).rationalCohomology 5, pushforward b 5 5 5 hD hP (pullback b 5 α) = α) ∧
      ∀ β : W.rationalCohomology 5, pushforward f 5 5 5 hD hW (pullback f 5 β) = (1536 : ℚ) • β := by
  obtain ⟨W,π,v,hπ,hv,h,hTarget⟩ := exists_gaussianMarkedQuotient p
  obtain ⟨D,b,f,u,hb,hf,hu,hub,huf,hB,hF,hGen,hbDeg,hfDeg,hD,hW,hP,hLeft,hRight⟩ :=
    exists_gaussianMarkedCompactBettiTrace_over p hp W π v hπ hv h hTarget
  exact ⟨D,W,b,f,π,u,v,hb,hf,hπ,hu,hv,h,hub,huf,hB,hF,hTarget,hGen,hbDeg,hfDeg,hD,hW,hP,hLeft,hRight⟩

#print axioms exists_gaussianMarkedCompactBettiTrace_over
#print axioms exists_gaussianMarkedCompactBettiTrace

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
