import MumfordUpstream.PolarBoxWallCup
import MumfordUpstream.CurveRelativeExcision
import MumfordUpstream.RelativeIntervalSubdivision

/-! Relative evaluation of finite weighted paths against a compactly
supported dual on the original curve. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open TransverseSquareOrientation (relativeRationalCochainsMap_comp)
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ

/-- Extending the compact stage from the carrying open to the original
curve preserves its evaluation on each path in the crossing chart. -/
theorem compactSupportOpenStage_relativePath_evaluation
    (X : TopCat.{0}) [T2Space X] (U : Opens X) (W : Opens U) (K : Compacts U)
    (a : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (A : Set W)
    (fW : Set.MapsTo (subspaceInclusion (TopCat.of U) (W : Set U)) A (K : Set U)ᶜ) :
    let i := Opens.inclusion' (X := X) U
    let j := subspaceInclusion (TopCat.of U) (W : Set U)
    let L := CompactSupportExcision.openSupportImage (X := X) U K
    let aM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv a
    ∀ (g : Set.MapsTo (j ≫ i) A (L : Set X)ᶜ)
      (p : TopCat.I ⟶ TopCat.of W) (hp₀ : p 0 ∈ A) (hp₁ : p 1 ∈ A),
      relativeHomologyEvaluation Q X (L : Set X)ᶜ 1 aM
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle (p ≫ (j ≫ i)) (g hp₀) (g hp₁))) =
      relativeHomologyEvaluation Q (TopCat.of W) A 1 (relativeSingularCohomologyMap Q j fW 1 a)
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) := by
  intro i j L aM g p hp₀ hp₁
  let fU : Set.MapsTo i (K : Set U)ᶜ (L : Set X)ᶜ := by
    rintro x hx ⟨y,hy,he⟩
    exact hx ((Subtype.ext he) ▸ hy)
  have hU : relativeSingularCohomologyMap Q i fU 1 aM = a := by
    have h := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv_hom_id_apply a
    exact h
  have hComp :
      relativeSingularCohomologyMap Q (j ≫ i) g 1 aM =
      relativeSingularCohomologyMap Q j fW 1 a := by
    have hC := congrArg (fun k => HomologicalComplex.homologyMap k 1)
      (relativeRationalCochainsMap_comp j i fW fU)
    rw [HomologicalComplex.homologyMap_comp] at hC
    have h := ConcreteCategory.congr_hom hC aM
    rw [ConcreteCategory.comp_apply] at h
    exact h.symm.trans (congrArg (relativeSingularCohomologyMap Q j fW 1) hU)
  have hNat := RelativeUniversalCoefficientNaturality.Cycles.relativeHomologyEvaluation_naturality Q
    (j ≫ i) g 1 aM (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁))
  rw [hComp,relativePathClass_map] at hNat
  exact hNat.symm

/-- The projection of a closed weighted edge chain can be evaluated
term by term whenever every chosen edge has endpoints in the
complementary subspace. -/
theorem relativeHomologyEvaluation_weighted_edges
    {X : TopCat.{0}} (A : Set X) (a : relativeSingularCohomology Q X A 1)
    {ι : Type} (I : Finset ι) (p : ι → (TopCat.I ⟶ X)) (w : ι → ℚ)
    (h₀ : ∀ j, p j 0 ∈ A) (h₁ : ∀ j, p j 1 ∈ A)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) X) 1)
    (hz : z.val = ∑ j ∈ I, w j • periodEdge (R := ℚ) (p j)) :
    Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X A 1 a)
        (ChainRepresentatives.chainClass _ 1 z) =
      ∑ j ∈ I, w j *
        relativeHomologyEvaluation Q X A 1 a
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle (p j) (h₀ j) (h₁ j))) := by
  obtain ⟨a₀,rfl⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q X A) 1 a
  rw [← relativeHomologyEvaluation_projection,chainClass_naturality,relativeHomologyEvaluation_class_class]
  change relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
    ((relativeScalarChainProjection ℚ X A).f 1 z.val) = _
  rw [hz,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,relativeHomologyEvaluation_class_class]
  rfl

theorem relativeHomologyEvaluation_edge_eq_zero_of_range
    {X : TopCat.{0}} (A : Set X) (a : relativeSingularCohomology Q X A 1)
    (p : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ A) :
    relativeHomologyEvaluation Q X A 1 a
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle p (hp 0) (hp 1))) = 0 := by
  obtain ⟨a₀,rfl⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q X A) 1 a
  rw [relativeHomologyEvaluation_class_class]
  change relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
    ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p)) = 0
  rw [relativePeriodEdge_eq_zero p hp,map_zero]

/-- When a closed representative consists of two tails and one arc,
only the arc contributes if both tails miss the support. -/
theorem relativeHomologyEvaluation_arc_of_two_tails
    {X : TopCat.{0}} (A : Set X) (a : relativeSingularCohomology Q X A 1)
    (p q g : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A)
    (hg₀ : g 0 ∈ A) (hg₁ : g 1 ∈ A)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) X) 1)
    (hz : z.val = periodEdge (R := ℚ) p - periodEdge (R := ℚ) q + periodEdge (R := ℚ) g) :
    Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X A 1 a)
        (ChainRepresentatives.chainClass _ 1 z) =
      relativeHomologyEvaluation Q X A 1 a
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle g hg₀ hg₁)) := by
  let P : Fin 3 → (TopCat.I ⟶ X) := ![p,q,g]
  let W : Fin 3 → ℚ := ![1,-1,1]
  have h₀ (j : Fin 3) : P j 0 ∈ A := by
    fin_cases j
    · exact hp 0
    · exact hq 0
    · exact hg₀
  have h₁ (j : Fin 3) : P j 1 ∈ A := by
    fin_cases j
    · exact hp 1
    · exact hq 1
    · exact hg₁
  have hSum : z.val = ∑ j : Fin 3, W j • periodEdge (R := ℚ) (P j) := by
    rw [Fin.sum_univ_three]
    change z.val = (1 : ℚ) • periodEdge (R := ℚ) p +
      (-1 : ℚ) • periodEdge (R := ℚ) q + (1 : ℚ) • periodEdge (R := ℚ) g
    simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using hz
  have h := relativeHomologyEvaluation_weighted_edges A a Finset.univ P W h₀ h₁ z hSum
  rw [h,Fin.sum_univ_three]
  change (1 : ℚ) * relativeHomologyEvaluation Q X A 1 a
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p (hp 0) (hp 1))) +
      (-1 : ℚ) * relativeHomologyEvaluation Q X A 1 a
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle q (hq 0) (hq 1))) +
      (1 : ℚ) * relativeHomologyEvaluation Q X A 1 a
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle g hg₀ hg₁)) = _
  rw [relativeHomologyEvaluation_edge_eq_zero_of_range A a p hp,
    relativeHomologyEvaluation_edge_eq_zero_of_range A a q hq]
  ring

#print axioms compactSupportOpenStage_relativePath_evaluation
#print axioms relativeHomologyEvaluation_weighted_edges
#print axioms relativeHomologyEvaluation_edge_eq_zero_of_range
#print axioms relativeHomologyEvaluation_arc_of_two_tails

end

end MumfordUpstream
