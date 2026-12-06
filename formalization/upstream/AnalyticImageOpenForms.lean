import MumfordUpstream.NativeHolomorphicExteriorPullback
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.HolomorphicEmbeddingRestriction

/-! Pullback by a genuine open immersion is an isomorphism on forms over
opens contained in its image, and commutes with the native differential. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Open.HolomorphicEmbeddingRestriction.Constructions
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)
  [IsOpenImmersion f.left]

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev k := schemeComplexPoints.map f
private abbrev s := IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map f ω
private abbrev e := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f
private abbrev D (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom]
    (U : Opens (schemeComplexPoints Z)) (q : ℕ) :=
  Holomorphic.DeRhamComplex.forms (E Z) U q

variable (U : Opens (schemeComplexPoints Y)) (hU : (U : Set (schemeComplexPoints Y)) ⊆ Set.range (k f))

private abbrev r := restrictedHomeomorph (k f) (s f) (e f) U hU

private theorem rInv_smooth :
    ContMDiff 𝓘(ℂ, E Y) 𝓘(ℂ, E X) ∞ (r f U hU).symm :=
  (restrictedHomeomorph_symm_analytic (k f) (s f) (e f) U hU
    (IntrinsicOpenDifferential.mfderiv_nativeScheme_openImmersion_bijective f)).of_le (by simp)

private theorem r_apply (z : preimageOpen f U) : r f U hU z = analyticOpenRestriction f U z :=
  Subtype.ext (restrictedHomeomorph_val (k f) (s f) (e f) U hU z)

include hU in
theorem holomorphicExteriorToPushforward_apply_injective (q : ℕ) :
    Function.Injective (fun a : D Y U q => (holomorphicExteriorToPushforward f q).val.app (op U) a) := by
  let e₀ := r f U hU
  let e₁ := rInv_smooth f U hU
  have hId : analyticOpenRestriction f U ∘ e₀.symm = id := by
    funext x
    exact (r_apply f U hU (e₀.symm x)).symm.trans (e₀.apply_symm_apply x)
  intro a b hab
  change HolomorphicPullback.pullback (analyticOpenRestriction f U)
    (analyticOpenRestriction_contMDiff f U) q a =
      HolomorphicPullback.pullback (analyticOpenRestriction f U)
        (analyticOpenRestriction_contMDiff f U) q b at hab
  let u := analyticOpenRestriction f U
  let h_u := analyticOpenRestriction_contMDiff f U
  have hComp (c : D Y U q) :
      HolomorphicPullback.pullback e₀.symm e₁ q (HolomorphicPullback.pullback u h_u q c) = c := by
    have h₁ := (HolomorphicPullback.pullback_comp e₀.symm e₁ u h_u q c).symm
    refine h₁.trans ?_
    have hEq (v w : U → U) (hv : ContMDiff 𝓘(ℂ,E Y) 𝓘(ℂ,E Y) ∞ v)
        (hw : ContMDiff 𝓘(ℂ,E Y) 𝓘(ℂ,E Y) ∞ w) (hvw : v = w) :
        HolomorphicPullback.pullback v hv q c = HolomorphicPullback.pullback w hw q c := by
      subst w
      rfl
    exact (hEq _ id (h_u.comp e₁) contMDiff_id hId).trans
      (HolomorphicPullback.pullback_id q c)
  exact (hComp a).symm.trans ((congrArg (HolomorphicPullback.pullback e₀.symm e₁ q) hab).trans
    (hComp b))

omit [IsOpenImmersion f.left] in
theorem holomorphicExteriorToPushforward_d (q : ℕ) (a : D Y U q) :
    Holomorphic.DeRhamComplex.differential (E X) (preimageOpen f U) q
      ((holomorphicExteriorToPushforward f q).val.app (op U) a) =
    (holomorphicExteriorToPushforward f (q+1)).val.app (op U)
      (Holomorphic.DeRhamComplex.differential (E Y) U q a) := by
  rw [holomorphicExteriorToPushforward_apply,holomorphicExteriorToPushforward_apply]
  exact (HolomorphicPullback.pullback_differential (analyticOpenRestriction f U)
    (analyticOpenRestriction_contMDiff f U) q a)

#print axioms holomorphicExteriorToPushforward_apply_injective
#print axioms holomorphicExteriorToPushforward_d

end
end MumfordUpstream.NativeHolomorphicExteriorPullback

