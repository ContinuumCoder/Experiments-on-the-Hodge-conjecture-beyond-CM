import MumfordUpstream.BranchGysin
import MumfordUpstream.FiniteBranchNeighborhoods
import MumfordUpstream.GeometricConiveau

/-! # Supported classes on the full branch boundary -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.Coniveau MumfordUpstream.FiniteBranchNeighborhoods
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- One open neighborhood of the full union of marked inverse images kills
the restriction of every ordered five-factor cup. -/
theorem span_fiveFactorCup_zero_near_branch_union {P : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (F : ∀ i, Set (C i).analyticSpace)
    (hF : ∀ i, (F i).Finite) :
    ∃ O : Opens P.analyticSpace, (⋃ i, (pointsMap (pr i)) ⁻¹' F i) ⊆ (O : Set P.analyticSpace) ∧
      ∀ b ∈ Submodule.span ℚ (range (fiveFactorCup C pr)),
        Functor.singularCohomologyPullback Q O.inclusion' 5 b = 0 := by
  classical
  choose U hU hu using fun i =>
    exists_open_neighborhood_singularCohomology_isZero (X := TopCat.of (C i).analyticSpace)
      (E := Fin (C i).complexDimension → ℂ) (F i) (hF i)
  let Z (i : Fin 5) : Set P.analyticSpace := (pointsMap (pr i)) ⁻¹' ((U i : Set (C i).analyticSpace)ᶜ)
  let T := (((Z 0 ∩ Z 1) ∩ Z 2) ∩ Z 3) ∩ Z 4
  let D : Set P.analyticSpace := ⋃ i, (pointsMap (pr i)) ⁻¹' F i
  have hZ (i : Fin 5) : IsClosed (Z i) := (U i).isOpen.isClosed_compl.preimage (pointsMap (pr i)).hom.continuous
  have hT : IsClosed T := (((hZ 0).inter (hZ 1)).inter (hZ 2)).inter (hZ 3) |>.inter (hZ 4)
  have hDT : D ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxD, hxT⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
    have he : x ∈ Z i := by
      fin_cases i <;> simp only [T, mem_inter_iff] at hxT <;> tauto
    exact he (hU i hi)
  have hPull (i : Fin 5) (v : (C i).rationalCohomology 1) :
      pullback (pr i) 1 v ∈ supportedCohomology P (Z i) 1 := by
    apply pullback_mem_supportedCohomology (pr i) (Subset.rfl : Z i ⊆ Z i) 1
    rw [supportedCohomology_eq_ker, compl_compl, LinearMap.mem_ker]
    let r := subspaceCohomologyRestriction Q (TopCat.of (C i).analyticSpace)
      (U i : Set (C i).analyticSpace) 1
    have hz := (hu i 1 (by decide)).eq_zero_of_tgt r
    change r v = 0
    rw [hz]
    rfl
  have hCup (v : ∀ i, (C i).rationalCohomology 1) :
      fiveFactorCup C pr v ∈ supportedCohomology P T 5 := by
    have h₂ := cup_mem_supportedCohomology P (hZ 0) (hZ 1) 1 1 (hPull 0 (v 0)) (hPull 1 (v 1))
    have h₃ := cup_mem_supportedCohomology P ((hZ 0).inter (hZ 1)) (hZ 2) 2 1 h₂ (hPull 2 (v 2))
    have h₄ := cup_mem_supportedCohomology P (((hZ 0).inter (hZ 1)).inter (hZ 2)) (hZ 3) 3 1 h₃
      (hPull 3 (v 3))
    exact cup_mem_supportedCohomology P ((((hZ 0).inter (hZ 1)).inter (hZ 2)).inter (hZ 3)) (hZ 4) 4 1
      h₄ (hPull 4 (v 4))
  have hSpan : Submodule.span ℚ (range (fiveFactorCup C pr)) ≤ supportedCohomology P T 5 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact hCup v
  refine ⟨⟨Tᶜ, hT.isOpen_compl⟩, ?_, ?_⟩
  · intro x hx hxT
    have hmem : x ∈ D ∩ T := ⟨hx, hxT⟩
    simp only [hDT, mem_empty_iff_false] at hmem
  · intro b hb
    have h := hSpan hb
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker] at h
    exact h

/-- Pairing against the span of ordered five-factor cups kills every class
supported on the full union of marked inverse images. -/
theorem projectedSupported_eq_zero_of_branch_union {P : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (F : ∀ i, Set (C i).analyticSpace)
    (hF : ∀ i, (F i).Finite)
    (hP : 5 + 5 = 2 * P.complexDimension)
    (proj adjoint : Module.End ℚ (P.rationalCohomology 5))
    (hAdjoint : ∀ a b, pairing P 5 5 hP (proj a) b = pairing P 5 5 hP a (adjoint b))
    (hImage : ∀ b, adjoint b ∈ Submodule.span ℚ (range (fiveFactorCup C pr)))
    (a : P.rationalCohomology 5)
    (ha : a ∈ supportedCohomology P (⋃ i, (pointsMap (pr i)) ⁻¹' F i) 5) : proj a = 0 := by
  obtain ⟨O, hO, hzero⟩ := span_fiveFactorCup_zero_near_branch_union C pr F hF
  let D : Set P.analyticSpace := ⋃ i, (pointsMap (pr i)) ⁻¹' F i
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i =>
    (hF i).isClosed.preimage (pointsMap (pr i)).hom.continuous
  have hDT : D ∩ ((O : Set P.analyticSpace)ᶜ) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => hx.2 (hO hx.1))
  have hvan (b : P.rationalCohomology 5) : pairing P 5 5 hP (proj a) b = 0 := by
    have hb : adjoint b ∈ supportedCohomology P ((O : Set P.analyticSpace)ᶜ) 5 := by
      rw [supportedCohomology_eq_ker, compl_compl, LinearMap.mem_ker]
      exact hzero _ (hImage b)
    have h := cup_mem_supportedCohomology P hD O.isOpen.isClosed_compl 5 5 ha hb
    rw [hDT, supportedCohomology_empty, Submodule.mem_bot] at h
    rw [hAdjoint, pairing_eq_evaluate_cup, h, map_zero, LinearMap.zero_apply]
  apply (ConcreteCategory.bijective_of_isIso (P.poincareDuality 5 5 hP).hom).injective
  change (P.poincareDuality 5 5 hP).hom.hom (proj a) = (P.poincareDuality 5 5 hP).hom.hom 0
  rw [map_zero]
  let H := (Evaluation.singularScalarChains (R := ℚ) (TopCat.of P.analyticSpace)).homology 5
  let : Module.Free ℚ H := Module.Free.of_divisionRing ℚ H
  let : Module.Projective ℚ H := Module.Projective.of_free
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro φ
  obtain ⟨b, rfl⟩ := (UniversalCoefficient.singularUniversalCoefficientEquiv
    (F := ℚ) (TopCat.of P.analyticSpace) 5).surjective φ
  change pairing P 5 5 hP (proj a) b = Evaluation.singularEvaluation Q (TopCat.of P.analyticSpace) 5 b 0
  simpa only [map_zero] using hvan b

#print axioms span_fiveFactorCup_zero_near_branch_union
#print axioms projectedSupported_eq_zero_of_branch_union

end

end Mumford.Betti
