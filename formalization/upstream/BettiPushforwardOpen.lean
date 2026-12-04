import MumfordUpstream.CompactSupportOpenProper
import MumfordUpstream.BettiPushforward
import OAI.AlgebraicTopology.Duality.Poincare.CanonicalCapNaturality

/-! # Open base change for proper Betti pushforward -/

namespace MumfordUpstream.BettiPushforwardOpen

open CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.CompactSupportOpenProper MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.of ℚ ℚ
private abbrev top (X : Variety) := TopCat.of X.analyticSpace
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology C X n
private abbrev E (X : TopCat.{0}) (n : ℕ) := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) X n

/-- A continuous map out of a compact space remains proper over an open in
a Hausdorff target. Its restriction is the closed graph in the product
with that open, followed by the compact-fibre projection. -/
theorem inverseImageOpenMap_isProperMap_of_compact {X Y : TopCat.{0}} [CompactSpace X] [T2Space Y]
    (p : X ⟶ Y) (V : Opens Y) : IsProperMap (inverseImageOpenMap p V) := by
  let U := (Opens.map p).obj V
  let g := inverseImageOpenMap p V
  let G : Set (X × V) := {z | p z.1 = z.2.val}
  have hG : IsClosed G := isClosed_eq (p.hom.continuous.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  let e : U ≃ₜ G :=
    { toFun := fun x => ⟨(x.val, g x), rfl⟩
      invFun := fun z => ⟨z.val.1, show p z.val.1 ∈ V from z.property.symm ▸ z.val.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext z.property))
      continuous_toFun := (continuous_subtype_val.prodMk g.hom.continuous).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }
  have hS : IsProperMap (Prod.snd : X × V → V) := isProperMap_snd_of_compactSpace
  have h := (hS.restrict hG).comp e.isProperMap
  exact h

variable {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (V : Opens (top Y))

private abbrev U := (Opens.map (pointsMap f)).obj V
private abbrev g := inverseImageOpenMap (pointsMap f) V
private abbrev hypProper := IsProperMap (g f V)

private def dualityTranspose (hg : hypProper f V) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension) :=
  (Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) n q (by omega)).inv ≫
    compactSupportedCohomologyProperPullback C (g f V) hg n ≫
      (Manifold.complexManifoldPoincareDuality X.complexDimension (M := U f V) n p (by omega)).hom

/-- Proper pushforward on the two actual open complex manifolds is the
dual of proper pullback on compactly supported classes. -/
def openPushforward (hg : hypProper f V) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension) :
    H (TopCat.of (U f V)) p →ₗ[ℚ] H (TopCat.of V) q :=
  (E (TopCat.of V) q).symm.toLinearMap.comp
    ((LinearMap.lcomp ℚ ℚ (dualityTranspose f V hg p q n hp hq).hom).comp
      (E (TopCat.of (U f V)) p).toLinearMap)

theorem openPushforward_eval (hg : hypProper f V) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (a : H (TopCat.of (U f V)) p) (b : compactSupportedCohomology C (TopCat.of V) n) :
    Evaluation.singularEvaluation C (TopCat.of V) q (openPushforward f V hg p q n hp hq a)
      ((Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) n q (by omega)).hom b) =
    Evaluation.singularEvaluation C (TopCat.of (U f V)) p a
      ((Manifold.complexManifoldPoincareDuality X.complexDimension (M := U f V) n p (by omega)).hom
        (compactSupportedCohomologyProperPullback C (g f V) hg n b)) := by
  let DX := Manifold.complexManifoldPoincareDuality X.complexDimension (M := U f V) n p (by omega)
  let DY := Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) n q (by omega)
  let dt := dualityTranspose f V hg p q n hp hq
  let e := E (TopCat.of V) q
  let e' := E (TopCat.of (U f V)) p
  let w := (LinearMap.lcomp ℚ ℚ dt.hom) (e' a)
  have ha : e (e.symm w) = w := LinearEquiv.apply_symm_apply e w
  change e (e.symm w) (DY.hom b) = e' a (DX.hom (compactSupportedCohomologyProperPullback C (g f V) hg n b))
  rw [ha]
  have hb : DY.inv (DY.hom b) = b := ConcreteCategory.congr_hom DY.hom_inv_id b
  change e' a (DX.hom (compactSupportedCohomologyProperPullback C (g f V) hg n (DY.inv (DY.hom b)))) = _
  rw [hb]

private theorem evaluation_restrict_compactStage {Z : Variety} (W : Opens (top Z)) (n p : ℕ)
    (hp : n + p = 2 * Z.complexDimension) (a : Z.rationalCohomology p)
    (b : compactSupportedCohomology C (TopCat.of W) n) :
    Evaluation.singularEvaluation C (TopCat.of W) p (Functor.singularCohomologyPullback C W.inclusion' p a)
      ((Manifold.complexManifoldPoincareDuality Z.complexDimension (M := W) n p hp).hom b) =
      pairing Z n p hp (compactSupportedCohomologyForget C (top Z) n (compactSupportOpenExtension W n b)) a := by
  let P := Manifold.complexManifoldPoincareDuality Z.complexDimension (M := W) n p hp
  let B := compactSupportOpenExtension W n b
  have hcap := ConcreteCategory.congr_hom (CompactMeaning.compactSupportCap_eq_ordinaryCap
    Z.complexDimension (M := Z.analyticSpace) n p hp) B
  change (Z.poincareDuality n p hp).hom (compactSupportedCohomologyForget C (top Z) n B) =
    ComplexManifoldCap.complexManifoldCompactSupportCap Z.complexDimension (M := Z.analyticSpace) n p hp B at hcap
  have hopen := CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply Z.complexDimension W n p hp b
  calc
    _ = Evaluation.singularEvaluation C (top Z) p a
        (EvaluationNaturality.singularHomologyPushforward (R := ℚ) W.inclusion' p (P.hom b)) :=
      EvaluationNaturality.singularEvaluation_naturality C W.inclusion' p a (P.hom b)
    _ = _ := by
      unfold pairing
      rw [hcap, hopen]
      rfl

/-- Restriction of a genuine proper pushforward to an open equals the
pushforward along the actual preimage open, normalized by complex orientation. -/
theorem restrict_pushforward_eq_openPushforward (hf : IsProperMap (pointsMap f)) (hg : hypProper f V)
    (p q n : ℕ) (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (a : X.rationalCohomology p) :
    Functor.singularCohomologyPullback C V.inclusion' q (pushforward f p q n hp hq a) =
      openPushforward f V hg p q n hp hq (Functor.singularCohomologyPullback C (U f V).inclusion' p a) := by
  let W := U f V
  have hp' : n + p = 2 * X.complexDimension := by omega
  have hq' : n + q = 2 * Y.complexDimension := by omega
  let PX := Manifold.complexManifoldPoincareDuality X.complexDimension (M := W) n p hp'
  let PY := Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) n q hq'
  let fV := compactSupportedCohomologyProperPullback C (g f V) hg n
  let β := pushforward f p q n hp hq a
  apply (E (TopCat.of V) q).injective
  apply LinearMap.ext
  intro z
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso PY.hom).surjective z
  let B := compactSupportedCohomologyForget C (top Y) n (compactSupportOpenExtension V n b)
  let A := compactSupportedCohomologyForget C (top X) n (compactSupportOpenExtension W n (fV b))
  have hbase := compactSupportOpenExtension_properPullback (pointsMap f) V hf hg n
  have hbase' := ConcreteCategory.congr_hom hbase b
  have hbase'' : compactSupportedCohomologyProperPullback C (pointsMap f) hf n (compactSupportOpenExtension V n b) =
      compactSupportOpenExtension W n (fV b) := hbase'
  have hPB : pullback f n B = A := by
    have h := ConcreteCategory.congr_hom
      (compactSupportedCohomologyProperPullback_forget C (pointsMap f) hf n) (compactSupportOpenExtension V n b)
    change compactSupportedCohomologyForget C (top X) n
      (compactSupportedCohomologyProperPullback C (pointsMap f) hf n (compactSupportOpenExtension V n b)) = pullback f n B at h
    exact h.symm.trans (congrArg (compactSupportedCohomologyForget C (top X) n).hom hbase'')
  have hsign : ((-1 : ℚ) ^ (n * q)) * ((-1 : ℚ) ^ (p * n)) = 1 := by
    have hn : n * q + p * n = n * (q + p) := by ring
    have hd : (q + p) % 2 = 0 := by omega
    have hnd : n * (q + p) = 2 * (n * ((q + p) / 2)) := by
      have h : q + p = 2 * ((q + p) / 2) := by omega
      nth_rw 1 [h]
      ring
    rw [← pow_add, hn, hnd, pow_mul]
    norm_num
  change Evaluation.singularEvaluation C (TopCat.of V) q (Functor.singularCohomologyPullback C V.inclusion' q β) (PY.hom b) =
    Evaluation.singularEvaluation C (TopCat.of V) q
      (openPushforward f V hg p q n hp hq (Functor.singularCohomologyPullback C W.inclusion' p a)) (PY.hom b)
  rw [evaluation_restrict_compactStage V n q hq', openPushforward_eval]
  calc
    pairing Y n q hq' B β = (-1 : ℚ) ^ (n * q) • pairing Y q n hq β B :=
      pairing_graded_comm Y n q hq' hq B β
    _ = (-1 : ℚ) ^ (n * q) • pairing X p n hp a A := by rw [pairing_pushforward, hPB]
    _ = pairing X n p hp' A a := by rw [pairing_graded_comm X p n hp hp' a A, smul_smul, hsign, one_smul]
    _ = _ := (evaluation_restrict_compactStage W n p hp' a (fV b)).symm

#print axioms openPushforward_eval
#print axioms restrict_pushforward_eq_openPushforward

end

end MumfordUpstream.BettiPushforwardOpen
