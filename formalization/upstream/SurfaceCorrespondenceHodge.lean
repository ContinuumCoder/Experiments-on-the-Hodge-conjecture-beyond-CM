import MumfordUpstream.BettiPushforwardComposition
import MumfordUpstream.MumfordNativeCycleHodge
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Algebraicity
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.CycleOperations
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving

/-! Proper even Gysin maps preserve rational Hodge classes with the
indicated degree shift. In particular, a correspondence on a fourfold
times a threefold carries Hodge classes in degree four to Hodge classes
in degree two. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CyclePushPairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Pairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences (evenPushforward_eq_native rationalCycleClass_mem_hodge)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1400000

private theorem pairing_pullback_offDiagonal {P Y : Variety} (f : P.toOver ⟶ Y.toOver)
    (p r : ℕ) (hP : (p + p) + (r + r) = 2 * P.complexDimension)
    (a : P.complexCohomology (p + p)) (ha : a ∈ P.pureBettiSubspace p p)
    (b : Y.complexCohomology (r + r)) (hb : b ∈ offDiagonalBettiSubspace Y r) :
    projectiveComplexPairing P (p + p) (r + r) hP a (P.complexBettiPullback f (r + r) b) = 0 := by
  let L := (projectiveComplexPairing P (p + p) (r + r) hP a).comp (P.complexBettiPullback f (r + r)).hom
  apply linearMap_eq_zero_on_offDiagonal Y r L ?_ b hb
  intro i hi v hv
  have hn := (bidegree_ne_diagonal_iff r i).mp hi
  have h := i.property
  have hP' : (p + p) + (i.val.1 + i.val.2) = 2 * P.complexDimension := by omega
  let v' := cast (congrArg (fun d => (Y.complexCohomology d : Type)) i.property.symm) v
  have hv' : v' ∈ Y.pureBettiSubspace i.val.1 i.val.2 :=
    (hodgePiece_mem_iff_native Y (r + r) i v).mp hv
  have hPull : P.complexBettiPullback f (i.val.1 + i.val.2) v' ∈ P.pureBettiSubspace i.val.1 i.val.2 :=
    P.complexBettiPullback_mem_pureBettiSubspace f i.val.1 i.val.2 hv'
  have hz := projectivePairing_zero_of_pure P p p i.val.1 i.val.2 hP' (by omega) a _ ha hPull
  have hCast := projectivePairing_cast_right P (p + p) i.property.symm hP hP' a
    (P.complexBettiPullback f (r + r) v)
  rw [← complexBettiPullback_cast f i.property.symm v] at hCast
  exact hCast.symm.trans hz

/-- The proper Betti pushforward takes a rational diagonal Hodge class to
the diagonal class in its target degree. -/
theorem properEvenPushforward_mem_rationalHodgeClasses {P Y : Variety} (f : P.toOver ⟶ Y.toOver)
    (hf : IsProper f.left) (p q : ℕ) (hdeg : p + Y.complexDimension = q + P.complexDimension)
    (hp : p ≤ P.complexDimension) (hq : q ≤ Y.complexDimension)
    (a : P.rationalCohomology (p + p)) (ha : a ∈ P.rationalHodgeClasses p) :
    Cycles.Functoriality.UnitCap.cohomologyPushforward f hf p q hdeg a ∈ Y.rationalHodgeClasses q := by
  let r := Y.complexDimension - q
  have hY : (q + q) + (r + r) = 2 * Y.complexDimension := by omega
  have hP : (p + p) + (r + r) = 2 * P.complexDimension := by omega
  let decom := OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration
  change Y.rationalCohomologyInclusion (q + q) (Cycles.Functoriality.UnitCap.cohomologyPushforward f hf p q hdeg a) ∈
    Y.pureBettiSubspace q q
  apply mem_diagonal_of_annihilates_offDiagonal (projectiveComplexPairing Y (q + q) (r + r) hY)
    (Y.pureBettiSubspace q q) (offDiagonalBettiSubspace Y q)
    (Y.pureBettiSubspace r r) (offDiagonalBettiSubspace Y r)
    (diagonal_sup_offDiagonal decom Y q) (diagonal_sup_offDiagonal decom Y r)
    (projectiveComplexPairing_left_nondegenerate Y (q + q) (r + r) hY)
    (projectivePairing_diagonal_offDiagonal Y q r hY)
    (projectivePairing_offDiagonal_diagonal Y q r hY)
  intro b hb
  have hpull := projectivePairing_cohomologyPushforward f hf p q (r + r) hdeg hp hP hY a b
  have hCap := projectiveComplexPairing_rational_cap P (p + p) (r + r) hP a
    (P.complexBettiPullback f (r + r) b)
  exact hpull.trans (hCap.symm.trans (pairing_pullback_offDiagonal f p r hP _ ha b hb))

theorem fourfoldToThreefold_cycleAction_mem_rationalHodgeClasses {X Y P : Variety}
    (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver) (hproper : IsProper second.left)
    (hP : P.complexDimension = 7) (hY : Y.complexDimension = 3)
    (z : RationalDimensionCycle P 3) (a : X.rationalCohomology 4) (ha : a ∈ X.rationalHodgeClasses 2) :
    pushforward second 10 2 4 (by omega) (by omega)
      (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) 6 4
        (P.rationalCycleClass 3 z) (pullback first 4 a)) ∈ Y.rationalHodgeClasses 1 := by
  let c := P.rationalCycleClass 3 z
  let b := pullback first 4 a
  let u := singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) 6 4 c b
  have hC : P.rationalCohomologyInclusion 6 c ∈ P.pureBettiSubspace 3 3 := rationalCycleClass_mem_hodge P 3 z
  have hb : P.rationalCohomologyInclusion 4 b ∈ P.pureBettiSubspace 2 2 := by
    have h := ConcreteCategory.congr_hom (P.rationalCohomologyInclusion_pullback first 4) a
    exact h.symm ▸ P.complexBettiPullback_mem_pureBettiSubspace first 2 2 ha
  have hu : u ∈ P.rationalHodgeClasses 5 := by
    change P.rationalCohomologyInclusion 10 u ∈ P.pureBettiSubspace 5 5
    have h := rationalToComplexCohomology_cup (TopCat.of P.analyticSpace) 6 4 c b
    change P.rationalCohomologyInclusion 10 u = singularCohomologyCup (R := ℂ) (TopCat.of P.analyticSpace) 6 4
      (P.rationalCohomologyInclusion 6 c) (P.rationalCohomologyInclusion 4 b) at h
    exact h.symm ▸ projectiveCup_mem_pure P 3 3 2 2 _ _ hC hb
  have he := evenPushforward_eq_native second hproper 5 1 4 (by omega) (by omega) (by omega)
  change pushforward second 10 2 4 (by omega) (by omega) u ∈ Y.rationalHodgeClasses 1
  rw [← LinearMap.congr_fun he u]
  exact properEvenPushforward_mem_rationalHodgeClasses second hproper 5 1 (by omega) (by omega) (by omega) u hu

/-- A diagonal class on a fourfold pushed through a smooth projective
threefold is a rational algebraic class on the final fourfold. -/
theorem fourfoldPushforward_via_threefold_geometric {T D X : Variety}
    (f : T.toOver ⟶ D.toOver) (j : D.toOver ⟶ X.toOver)
    (hT : T.complexDimension = 4) (hD : D.complexDimension = 3) (hX : X.complexDimension = 4)
    (c : T.rationalCohomology 4) (hc : c ∈ T.rationalHodgeClasses 2) :
    pushforward (f ≫ j) 4 4 4 (by omega) (by omega) c ∈ X.geometricAlgebraicClasses 2 := by
  have hf := projectiveMap_isProper f
  have hj := projectiveMap_isProper j
  let u := Cycles.Functoriality.UnitCap.cohomologyPushforward f hf 2 1 (by omega) c
  have hu : u ∈ D.rationalHodgeClasses 1 :=
    properEvenPushforward_mem_rationalHodgeClasses f hf 2 1 (by omega) (by omega) (by omega) c hc
  have hAlg : u ∈ D.geometricAlgebraicClasses 1 :=
    HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional D u hu
  have hJ : Cycles.Functoriality.UnitCap.cohomologyPushforward j hj 1 2 (by omega) u ∈
      X.geometricAlgebraicClasses 2 :=
    HodgeConjecture.CMReduction.CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
      j hj 1 2 (by omega) u hAlg
  have hF' : u = pushforward f 4 2 4 (by omega) (by omega) c :=
    LinearMap.congr_fun (evenPushforward_eq_native f hf 2 1 4 (by omega) (by omega) (by omega)) c
  have hJ' : Cycles.Functoriality.UnitCap.cohomologyPushforward j hj 1 2 (by omega) u =
      pushforward j 2 4 4 (by omega) (by omega) u :=
    LinearMap.congr_fun (evenPushforward_eq_native j hj 1 2 4 (by omega) (by omega) (by omega)) u
  rw [hJ', hF', pushforward_comp_eval] at hJ
  exact hJ

#print axioms properEvenPushforward_mem_rationalHodgeClasses
#print axioms fourfoldToThreefold_cycleAction_mem_rationalHodgeClasses
#print axioms fourfoldPushforward_via_threefold_geometric

end
end Mumford.Betti
