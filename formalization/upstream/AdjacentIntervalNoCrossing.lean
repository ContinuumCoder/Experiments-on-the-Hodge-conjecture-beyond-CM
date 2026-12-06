import MumfordUpstream.AdjacentIntervalReplacement
import MumfordUpstream.CyclicPeriodSupportedIntersection
import MumfordUpstream.CurveTransverseCap

/-! Removing the shared endpoint by a disjoint disk arc gives a
zero pairing of the original two rational interval classes. -/

namespace MumfordUpstream

open CategoryTheory Set TopologicalSpace
open Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ

private theorem relativeEvaluation_zero_of_avoiding_initial_arc
    {X D : TopCat.{0}} [ContractibleSpace D] (u : D ⟶ X)
    (a c : TopCat.I ⟶ X) (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (a₀ c₀ : unitInterval) (r s g : TopCat.I ⟶ D)
    (hr : affineTimePath 0 a₀ ≫ a = r ≫ u) (hs : affineTimePath 0 c₀ ≫ c = s ≫ u)
    (hrs : s 0 = r 0) (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1)
    (A : Set X) (α : relativeSingularCohomology Q X A 1)
    (hC : ∀ t : TopCat.I, (affineTimePath c₀ 1 ≫ c) t ∈ A)
    (hA : ∀ t : TopCat.I, (affineTimePath a₀ 1 ≫ a) t ∈ A)
    (hG : ∀ t : TopCat.I, (g ≫ u) t ∈ A) :
    Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X A 1 α)
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)) = 0 :=
  (relativeEvaluation_periodPathsDifference_initial_arc u a c h₀ h₁ a₀ c₀ r s g hr hs hrs hg₀ hg₁
    (g ≫ u) rfl A α hC hA (hG 0) (hG 1)).trans
    (relativeHomologyEvaluation_edge_eq_zero_of_range A α (g ≫ u) hG)

private theorem compactCurve_zero_evaluation_openStage
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    (U : Opens M) (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (u : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of U)).homology 1)
    (x y : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)).homology 1)
    (hα : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv u)
    (hPush : singularHomologyPushforward (R := ℚ) (subspaceInclusion (TopCat.of M) (U : Set M)) 1 u = x)
    (hEval : Evaluation.singularEvaluation Q (TopCat.of M) 1
        (relativeCohomologyInclusion Q (TopCat.of M)
          (CompactSupportExcision.openSupportImage (X := TopCat.of M) U K : Set M)ᶜ 1
          ((CompactSupportExcision.compactSupportOpenStageIso (X := TopCat.of M) U K 1).inv α)) y = 0) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl).inv x) y = 0 := by
  let E := Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl
  have hDual := compactCurvePoincareDual_openStage 1 rfl U u K α hα
  have hDual' := hDual.trans (congrArg (fun z => E.inv z) hPush)
  exact (congrArg (fun α => Evaluation.singularEvaluation Q (TopCat.of M) 1 α y) hDual').symm.trans hEval

theorem compactCurveIntervalDifference_noCrossing_pairing
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    {D : TopCat.{0}} [ContractibleSpace D] (u : D ⟶ TopCat.of M)
    (a c l k : TopCat.I ⟶ TopCat.of M)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k 0 = l 0) (k₁ : k 1 = l 1)
    (l₀ k₀' : unitInterval) (r s g : TopCat.I ⟶ D)
    (hr : affineTimePath 0 l₀ ≫ l = r ≫ u) (hs : affineTimePath 0 k₀' ≫ k = s ≫ u)
    (hStart : s 0 = r 0) (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1)
    (hTails : Disjoint (range a ∪ range c)
      (range (affineTimePath k₀' 1 ≫ k) ∪ range (affineTimePath l₀ 1 ≫ l)))
    (hArc : Disjoint (range a ∪ range c) (range (g ≫ u))) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1
        (congrArg (2 * ·) hd).symm).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k k₀ k₁)) = 0 := by
  subst d
  let X := TopCat.of M
  let p := affineTimePath k₀' 1 ≫ k
  let q := affineTimePath l₀ 1 ≫ l
  let A := g ≫ u
  let F : Set M := (range p ∪ range q) ∪ range A
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  have hF : IsClosed F := (((isCompact_range p.hom.continuous).union
    (isCompact_range q.hom.continuous)).union (isCompact_range A.hom.continuous)).isClosed
  let U : Opens M := ⟨Fᶜ,hF.isOpen_compl⟩
  let j := subspaceInclusion X (U : Set M)
  have hU : range a ∪ range c ⊆ (U : Set M) := fun _ hx =>
    Set.disjoint_left.mp (disjoint_union_right.mpr ⟨hTails,hArc⟩) hx
  let aU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨a t,hU (Or.inl (mem_range_self t))⟩,a.hom.continuous.subtype_mk _⟩
  let cU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨c t,hU (Or.inr (mem_range_self t))⟩,c.hom.continuous.subtype_mk _⟩
  have h₀U : cU 0 = aU 0 := Subtype.ext h₀
  have h₁U : cU 1 = aU 1 := Subtype.ext h₁
  let zU := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)
  obtain ⟨K,α,hα,_⟩ := complexCurvePoincareDual_has_compact_stage 1 (M := U) rfl zU
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
  have hOutside : F ⊆ (L : Set M)ᶜ := fun _ hx hy =>
    (CompactSupportExcision.openSupportImage_subset (X := X) U K hy) hx
  have hP (w : TopCat.I) : p w ∈ (L : Set M)ᶜ := hOutside (Or.inl (Or.inl (mem_range_self w)))
  have hQ (w : TopCat.I) : q w ∈ (L : Set M)ᶜ := hOutside (Or.inl (Or.inr (mem_range_self w)))
  have hA (w : TopCat.I) : A w ∈ (L : Set M)ᶜ := hOutside (Or.inr (mem_range_self w))
  have hAbs := relativeEvaluation_zero_of_avoiding_initial_arc (X := X) u l k k₀ k₁
    l₀ k₀' r s g hr hs hStart hg₀ hg₁ (L : Set M)ᶜ αM hP hQ hA
  have hPush : singularHomologyPushforward (R := ℚ) j 1 zU =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
    change singularHomologyPushforward (R := ℚ) j 1
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)) = _
    rw [singularHomologyPushforward_class]
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change (singularScalarChainMap (R := ℚ) j).f 1
      (periodEdge (R := ℚ) cU - periodEdge (R := ℚ) aU) = periodEdge (R := ℚ) c - periodEdge (R := ℚ) a
    rw [map_sub,periodEdge_pushforward,periodEdge_pushforward]
    rfl
  exact compactCurve_zero_evaluation_openStage U K α zU _ _ hα hPush hAbs

#print axioms compactCurveIntervalDifference_noCrossing_pairing

end

end MumfordUpstream
