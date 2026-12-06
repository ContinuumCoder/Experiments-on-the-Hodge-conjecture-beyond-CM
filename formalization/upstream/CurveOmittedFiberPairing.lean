import MumfordUpstream.LerayFiberRestriction
import MumfordUpstream.CurveDeletedFiberSupport
import MumfordUpstream.BettiPushforward

/-! # The projected residual from omitted fibres -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.Coniveau Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open MumfordUpstream.CurveDeletedFiberSupport
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- A degree-five class supported on finitely many fibres pairs to zero with
a class that restricts to zero on a neighborhood of each of those fibres. -/
theorem pairing_zero_on_omittedFibres_of_localZero {X : Variety} {B : TopCat.{0}} [T1Space B]
    (p : TopCat.of X.analyticSpace ⟶ B) (D : Finset B) (hX : 5 + 5 = 2 * X.complexDimension)
    (a b : X.rationalCohomology 5)
    (ha : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (p ⁻¹' (D : Set B)ᶜ) 5 a = 0)
    (hb : ∀ t ∈ D, ∃ U : Opens B, t ∈ U ∧
      Functor.singularCohomologyPullback Q ((Opens.map p).obj U).inclusion' 5 b = 0) :
    pairing X 5 5 hX a b = 0 := by
  let T : X.rationalCohomology 5 →ₗ[ℚ] ℚ :=
    { toFun := fun z => pairing X 5 5 hX z b
      map_add' := fun x y => congrArg (fun e : X.rationalCohomology 5 →ₗ[ℚ] ℚ => e b)
        ((pairingLinear X 5 5 hX).map_add x y)
      map_smul' := fun t x => congrArg (fun e : X.rationalCohomology 5 →ₗ[ℚ] ℚ => e b)
        ((pairingLinear X 5 5 hX).map_smul t x) }
  have hOne (t : B) (ht : t ∈ D) :
      (forgetSupported (TopCat.of X.analyticSpace) (p ⁻¹' {t}) 5).hom.range ≤ T.ker := by
    intro z hz
    obtain ⟨U, hU, h⟩ := hb t ht
    let O := (Opens.map p).obj U
    have hbO : b ∈ supportedCohomology X ((O : Set X.analyticSpace)ᶜ) 5 := by
      rw [supportedCohomology_eq_ker, compl_compl, LinearMap.mem_ker]
      exact h
    have hI : (p ⁻¹' ({t} : Set B)) ∩ ((O : Set X.analyticSpace)ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun y hy => hy.2 ?_)
      change p y ∈ U
      have he : p y = t := mem_singleton_iff.mp hy.1
      rwa [he]
    have hs := cup_mem_supportedCohomology X (isClosed_singleton.preimage p.hom.continuous)
      O.isOpen.isClosed_compl 5 5 hz hbO
    rw [hI, supportedCohomology_empty, Submodule.mem_bot] at hs
    change pairing X 5 5 hX z b = 0
    rw [pairing_eq_evaluate_cup, hs, map_zero, LinearMap.zero_apply]
  have hAll : (subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace)
      (p ⁻¹' (D : Set B)ᶜ) 5).hom.ker ≤ T.ker := by
    rw [deletedFibres_restriction_kernel]
    exact iSup_le (fun t => iSup_le (fun ht => hOne t ht))
  exact LinearMap.mem_ker.mp (hAll (LinearMap.mem_ker.mpr ha))

/-- Vanishing of the compact Leray edge supplies vanishing on the inverse
image of a neighborhood of every omitted parameter. -/
theorem pairing_zero_on_omittedFibres_of_zeroCompactEdge {X : Variety} {B : TopCat.{0}} [T1Space B]
    [LocallyPathConnectedSpace X.analyticSpace] [StronglyLocallyContractibleSpace X.analyticSpace]
    [MetrizableSpace X.analyticSpace]
    (p : TopCat.of X.analyticSpace ⟶ B) (I : InjectiveResolution (constantRationalSheaf (TopCat.of X.analyticSpace)))
    (s : B) (D : Finset B) (hX : 5 + 5 = 2 * X.complexDimension) (a b : X.rationalCohomology 5)
    (ha : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (p ⁻¹' (D : Set B)ᶜ) 5 a = 0)
    (hb : bettiCompactLerayEdge p I 5 s b = 0) : pairing X 5 5 hX a b = 0 :=
  pairing_zero_on_omittedFibres_of_localZero p D hX a b ha
    (fun t _ => bettiCompactLerayEdge_zero_neighborhood p I 5 s t b hb)

/-- Projected graph transfer kills the compact residual when the actual
transpose restriction vanishes near each omitted fibre. -/
theorem projectedGraphTransfer_zero_on_omittedFibres_of_localZero
    {X R W P : Variety} {B : TopCat.{0}} [T1Space B]
    (φ : TopCat.of X.analyticSpace ⟶ B) (D : Finset B)
    (π : X.toOver ⟶ W.toOver) (q : R.toOver ⟶ W.toOver) (p : R.toOver ⟶ P.toOver)
    (hX : 5 + 5 = 2 * X.complexDimension) (hR : 5 + 5 = 2 * R.complexDimension)
    (hW : 5 + 5 = 2 * W.complexDimension) (hP : 5 + 5 = 2 * P.complexDimension)
    (e e' : Module.End ℚ (P.rationalCohomology 5))
    (hAdj : ∀ x y, pairing P 5 5 hP (e x) y = pairing P 5 5 hP x (e' y))
    (hLocal : ∀ (y : P.rationalCohomology 5) (t : B), t ∈ D → ∃ U : Opens B, t ∈ U ∧
      Functor.singularCohomologyPullback Q ((Opens.map φ).obj U).inclusion' 5
        (pullback π 5 (pushforward q 5 5 5 hR hW (pullback p 5 (e' y)))) = 0)
    (a : X.rationalCohomology 5)
    (ha : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (φ ⁻¹' (D : Set B)ᶜ) 5 a = 0) :
    e (pushforward p 5 5 5 hR hP (pullback q 5 (pushforward π 5 5 5 hX hW a))) = 0 := by
  let w := pushforward π 5 5 5 hX hW a
  let u := e (pushforward p 5 5 5 hR hP (pullback q 5 w))
  have haux (b : P.rationalCohomology 5) : pairing P 5 5 hP u b = 0 := by
    let y := pullback p 5 (e' b)
    let z := pushforward q 5 5 5 hR hW y
    calc
      _ = pairing R 5 5 hR (pullback q 5 w) y := by
        change pairing P 5 5 hP (e (pushforward p 5 5 5 hR hP (pullback q 5 w))) b = _
        rw [hAdj, pairing_pushforward]
      _ = (-1 : ℚ) ^ (5 * 5 : ℕ) • pairing R 5 5 hR y (pullback q 5 w) :=
        pairing_middle_graded_comm R 5 hR _ _
      _ = (-1 : ℚ) ^ (5 * 5 : ℕ) • pairing W 5 5 hW z w :=
        congrArg ((-1 : ℚ) ^ (5 * 5 : ℕ) • ·) (pairing_pushforward q 5 5 5 hR hW y w).symm
      _ = pairing W 5 5 hW w z := by
        rw [pairing_middle_graded_comm W 5 hW z w, smul_smul]
        norm_num
      _ = pairing X 5 5 hX a (pullback π 5 z) := pairing_pushforward π 5 5 5 hX hW a z
      _ = 0 := pairing_zero_on_omittedFibres_of_localZero φ D hX a _ ha (hLocal b)
  change u = 0
  apply (ConcreteCategory.bijective_of_isIso (P.poincareDuality 5 5 hP).hom).injective
  change (P.poincareDuality 5 5 hP).hom.hom u = (P.poincareDuality 5 5 hP).hom.hom 0
  rw [map_zero]
  let H := (Evaluation.singularScalarChains (R := ℚ) (TopCat.of P.analyticSpace)).homology 5
  let : Module.Free ℚ H := Module.Free.of_divisionRing ℚ H
  let : Module.Projective ℚ H := Module.Projective.of_free
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro η
  obtain ⟨b, rfl⟩ := (UniversalCoefficient.singularUniversalCoefficientEquiv
    (F := ℚ) (TopCat.of P.analyticSpace) 5).surjective η
  change pairing P 5 5 hP u b = Evaluation.singularEvaluation Q (TopCat.of P.analyticSpace) 5 b 0
  simpa only [map_zero] using haux b

/-- Projected graph transfer kills the compact residual whenever its
actual transpose has zero compact Leray edge. -/
theorem projectedGraphTransfer_zero_on_omittedFibres {X R W P : Variety} {B : TopCat.{0}} [T1Space B]
    [LocallyPathConnectedSpace X.analyticSpace] [StronglyLocallyContractibleSpace X.analyticSpace]
    [MetrizableSpace X.analyticSpace]
    (φ : TopCat.of X.analyticSpace ⟶ B) (I : InjectiveResolution (constantRationalSheaf (TopCat.of X.analyticSpace)))
    (s : B) (D : Finset B)
    (π : X.toOver ⟶ W.toOver) (q : R.toOver ⟶ W.toOver) (p : R.toOver ⟶ P.toOver)
    (hX : 5 + 5 = 2 * X.complexDimension) (hR : 5 + 5 = 2 * R.complexDimension)
    (hW : 5 + 5 = 2 * W.complexDimension) (hP : 5 + 5 = 2 * P.complexDimension)
    (e e' : Module.End ℚ (P.rationalCohomology 5))
    (hAdj : ∀ x y, pairing P 5 5 hP (e x) y = pairing P 5 5 hP x (e' y))
    (hEdge : ∀ y : P.rationalCohomology 5, bettiCompactLerayEdge φ I 5 s
      (pullback π 5 (pushforward q 5 5 5 hR hW (pullback p 5 (e' y)))) = 0)
    (a : X.rationalCohomology 5)
    (ha : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (φ ⁻¹' (D : Set B)ᶜ) 5 a = 0) :
    e (pushforward p 5 5 5 hR hP (pullback q 5 (pushforward π 5 5 5 hX hW a))) = 0 :=
  projectedGraphTransfer_zero_on_omittedFibres_of_localZero φ D π q p hX hR hW hP e e' hAdj
    (fun y t _ => bettiCompactLerayEdge_zero_neighborhood φ I 5 s t _ (hEdge y)) a ha

#print axioms pairing_zero_on_omittedFibres_of_localZero
#print axioms projectedGraphTransfer_zero_on_omittedFibres_of_localZero
#print axioms projectedGraphTransfer_zero_on_omittedFibres

end

end Mumford.Betti
