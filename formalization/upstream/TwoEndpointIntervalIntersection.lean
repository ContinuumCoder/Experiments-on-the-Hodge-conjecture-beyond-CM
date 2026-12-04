import MumfordUpstream.PeriodBothEndpointReplacement
import MumfordUpstream.PeriodIntervalReversal
import MumfordUpstream.PolarBoxTransverseJump
import MumfordUpstream.PolarCircleIntersection

/-! Two disjoint polar neighborhoods compute the pairing of the
original closed classes after regularizing both ends of one class. -/

namespace MumfordUpstream

open CategoryTheory Set Metric TopologicalSpace Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.LocalHomology
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)

def twoEndAxis {X : TopCat} (a c : TopCat.I ⟶ X) : Bool → (TopCat.I ⟶ X)
  | false => c
  | true => affineTimePath 1 0 ≫ a

def twoEndOther {X : TopCat} (a c : TopCat.I ⟶ X) : Bool → (TopCat.I ⟶ X)
  | false => a
  | true => affineTimePath 1 0 ≫ c

structure IntervalEndCrossing {M : Type} [TopologicalSpace M] [T2Space M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M]
    (a c A : TopCat.I ⟶ TopCat.of M) where
  P : OpenPartialHomeomorph (ℝ × ℝ) M
  R : ℝ
  radius_pos : 0 < R
  box : square R ⊆ P.source
  source_zero : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source
  orientation : (openPartialLocalHomologyIsoTo
        (X := TopCat.of TransverseSquareOrientation.RealPlane) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) source_zero rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun n => ↥(localSingularHomology (TopCat.of M) (P 0) n))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0))
  axis : ∀ z ∈ square R, P z ∈ range a → z.2 = 0
  avoid : ∀ w : TopCat.I, c w ∉ P '' square R
  τ : ℝ → ℝ
  continuous_time : Continuous τ
  strict_time : StrictMono τ
  forward : ∀ v ∈ Icc (-R) R,
    ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩)
  backward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1
  r : ℝ
  u : C(ball (0 : ℂ) r,M)
  injective : Function.Injective u
  q : ℂ
  q_ne : q ≠ 0
  q_lt : ‖q‖ < r
  polar : ∀ z ∈ square R,
    ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
      P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩
  θ : ℝ
  ψ : ℝ
  theta_neg : θ < 0
  psi_pos : 0 < ψ
  neg_pi_lt : -Real.pi < θ
  lt_pi : ψ < Real.pi
  arc : A = branchDiskCircleArc (X := TopCat.of M) u q q_lt θ ψ

private theorem square_mono {R S : ℝ} (h : R ≤ S) : square R ⊆ square S := by
  rintro z ⟨h₀,h₁⟩
  exact ⟨Set.Icc_subset_Icc (neg_le_neg h) h h₀,Set.Icc_subset_Icc (neg_le_neg h) h h₁⟩

private theorem zero_mem_square {R : ℝ} (hR : 0 < R) : (0 : ℝ × ℝ) ∈ square R :=
  ⟨⟨neg_nonpos.mpr hR.le,hR.le⟩,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩

theorem range_twoEndAxisOther {X : TopCat} (a c : TopCat.I ⟶ X) (i : Bool) :
    range (twoEndAxis a c i) ∪ range (twoEndOther a c i) = range a ∪ range c := by
  cases i
  · exact union_comm _ _
  · have h : Function.Surjective (affineTimePath 1 0 : TopCat.I → TopCat.I) := by
      intro t
      refine ⟨ULift.up ⟨1-t.down.val,by have := t.down.property; constructor <;> linarith [this.1,this.2]⟩,?_⟩
      apply ULift.ext
      apply Subtype.ext
      change ((0:ℝ)-1)*(1-t.down.val)+1 = t.down.val
      ring
    change range (a ∘ (affineTimePath 1 0)) ∪ range (c ∘ (affineTimePath 1 0)) = _
    rw [h.range_comp,h.range_comp]

theorem IntervalEndCrossing.eval_compactStage
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    {a c A : TopCat.I ⟶ TopCat.of M} (g : IntervalEndCrossing 1 rfl a c A)
    (U : Opens M) (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (aU cU : TopCat.I ⟶ TopCat.of U) (h₀ : cU 0 = aU 0) (h₁ : cU 1 = aU 1)
    (hProjA : ∀ t, (aU t).val = a t) (hProjC : ∀ t, (cU t).val = c t)
    (hα : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀ h₁)))
    (R : ℝ) (hR : 0 < R) (hSub : square R ⊆ square g.R) (hBox : square R ⊆ g.P.source)
    (hθR : g.θ ≤ -(R/2)) (hψR : R/2 ≤ g.ψ)
    (hSect : ∀ z ∈ square R, g.P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2))
    (hCov : ∀ w : TopCat.I, A w ∈ U → ∃ z : strip R, g.P z.val = A w) :
    let X := TopCat.of M
    let L := CompactSupportExcision.openSupportImage (X := X) U K
    let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
    ∃ (hA₀ : A 0 ∈ (L : Set M)ᶜ) (hA₁ : A 1 ∈ (L : Set M)ᶜ),
      relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 αM
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle A hA₀ hA₁)) =
          (polarBoxOrientationScale : ℚ) := by
  intro X L αM
  obtain ⟨W,f,v,hf,hv,hvR,hK,hEval⟩ := exists_polarBox_commonStage_upwardJump 1 rfl U K α aU cU
    h₀ h₁ hα g.P R hR hBox g.source_zero g.orientation hSect
    (fun w hw => g.avoid w (Set.image_mono hSub (by rwa [hProjC w] at hw)))
    g.τ g.continuous_time g.strict_time
    (fun w hw => by
      have hwr : (w, (0 : ℝ)) ∈ square R := ⟨hw,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩
      obtain ⟨ht,he⟩ := g.forward w (hSub hwr).1
      exact ⟨ht,he.trans (hProjA _).symm⟩)
    (fun w hw t he => g.backward w (hSub hw) t (he.trans (hProjA t)))
  let A' := branchDiskCircleArc (X := X) g.u g.q g.q_lt g.θ g.ψ
  have hCov' (w : TopCat.I) (hw : A' w ∈ U) : ∃ z : strip R, g.P z.val = A' w := by
    have e : A w = A' w := congrArg (fun f : TopCat.I ⟶ X => f w) g.arc
    obtain ⟨z,hz⟩ := hCov w (e.symm ▸ hw)
    exact ⟨z,hz.trans e⟩
  have hBand (x : W) (h : x.val ∈ (K : Set U)) : |(f.symm x).val.2| ≤ v := by
    by_contra hn
    exact hK hn h
  have hPolar (x : ℝ × ℝ) (hx : x ∈ square R) := g.polar x (hSub hx)
  have hAngle := circleArc_support_in_angularBand X g.u g.injective g.q g.q_ne g.q_lt
    g.P R hR (hψR.trans_lt g.lt_pi) hPolar
    U W f hf K v hBand g.θ g.ψ (g.theta_neg.trans g.psi_pos).le g.neg_pi_lt g.lt_pi hCov'
  have hA₀ : A' 0 ∉ (L : Set M) := by
    intro h
    have hh := (abs_le.mp (hAngle 0 h)).1
    rw [coordinateIntervalPath_zero] at hh
    linarith only [hθR,hvR,hh]
  have hA₁ : A' 1 ∉ (L : Set M) := by
    intro h
    have hh := (abs_le.mp (hAngle 1 h)).2
    rw [coordinateIntervalPath_one] at hh
    linarith only [hψR,hvR,hh]
  have hJump := compactSupportOpenStage_circleArc_eval X g.u g.q g.q_lt g.P R hR
    hPolar U W f hf K α v hv hvR g.θ g.ψ hθR hψR _ hK hAngle hEval hA₀ hA₁
  let PropEval (x : TopCat.I ⟶ X) : Prop :=
    ∃ (h0 : x 0 ∈ (L : Set M)ᶜ) (h1 : x 1 ∈ (L : Set M)ᶜ),
      relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 αM
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle x h0 h1)) =
          (polarBoxOrientationScale : ℚ)
  have he : PropEval A' := ⟨hA₀,hA₁,hJump⟩
  exact g.arc.symm ▸ he

private theorem relativeHomologyEvaluation_neg_cochain
    {X : TopCat.{0}} {A : Set X}
    (α : relativeSingularCohomology Q X A 1) (z : (relativeScalarChains ℚ X A).homology 1) :
    relativeHomologyEvaluation Q X A 1 (-α) z = -relativeHomologyEvaluation Q X A 1 α z := by
  obtain ⟨a,rfl⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q X A) 1 α
  obtain ⟨w,rfl⟩ := ChainRepresentatives.chainClass_surjective (relativeScalarChains ℚ X A) 1 z
  rw [← map_neg,relativeHomologyEvaluation_class_class,relativeHomologyEvaluation_class_class]
  change relativeDegreewiseChainDualEquiv Q X A 1 (-a.val) w.val =
    -(relativeDegreewiseChainDualEquiv Q X A 1 a.val w.val)
  rw [map_neg,LinearMap.neg_apply]

/-- The same local chart computes a negative intersection when the
chosen compact dual is the opposite of the strip's oriented class. -/
theorem IntervalEndCrossing.eval_negative_compactStage
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    {a c A : TopCat.I ⟶ TopCat.of M} (g : IntervalEndCrossing 1 rfl a c A)
    (U : Opens M) (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (aU cU : TopCat.I ⟶ TopCat.of U) (h₀ : cU 0 = aU 0) (h₁ : cU 1 = aU 1)
    (hProjA : ∀ t, (aU t).val = a t) (hProjC : ∀ t, (cU t).val = c t)
    (hα : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      -((Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀ h₁))))
    (R : ℝ) (hR : 0 < R) (hSub : square R ⊆ square g.R) (hBox : square R ⊆ g.P.source)
    (hθR : g.θ ≤ -(R/2)) (hψR : R/2 ≤ g.ψ)
    (hSect : ∀ z ∈ square R, g.P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2))
    (hCov : ∀ w : TopCat.I, A w ∈ U → ∃ z : strip R, g.P z.val = A w) :
    let X := TopCat.of M
    let L := CompactSupportExcision.openSupportImage (X := X) U K
    let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
    ∃ (hA₀ : A 0 ∈ (L : Set M)ᶜ) (hA₁ : A 1 ∈ (L : Set M)ᶜ),
      relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 αM
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle A hA₀ hA₁)) =
          -(polarBoxOrientationScale : ℚ) := by
  let J := (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1).hom
  have hβ : J (-α) = (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀ h₁)) := by
    rw [map_neg]
    change -(CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α) = _
    rw [hα,neg_neg]
  obtain ⟨hA₀,hA₁,hEval⟩ := g.eval_compactStage U K (-α) aU cU h₀ h₁ hProjA hProjC
    hβ R hR hSub hBox hθR hψR hSect hCov
  let X := TopCat.of M
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let E := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv.hom
  change relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 (E (-α))
    (ChainRepresentatives.chainClass _ 1 (relativePathCycle A hA₀ hA₁)) = _ at hEval
  rw [map_neg,relativeHomologyEvaluation_neg_cochain] at hEval
  exact ⟨hA₀,hA₁,neg_eq_iff_eq_neg.mp hEval⟩

private theorem compactCurve_evaluation_of_negative_supportStage
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    (U : Opens M) (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (u : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of U)).homology 1)
    (x y : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)).homology 1)
    (hα : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv u)
    (hPush : singularHomologyPushforward (R := ℚ) (subspaceInclusion (TopCat.of M) (U : Set M)) 1 u = -x)
    (s : ℚ)
    (hEval : Evaluation.singularEvaluation Q (TopCat.of M) 1
        (relativeCohomologyInclusion Q (TopCat.of M)
          (CompactSupportExcision.openSupportImage (X := TopCat.of M) U K : Set M)ᶜ 1
          ((CompactSupportExcision.compactSupportOpenStageIso (X := TopCat.of M) U K 1).inv α)) y = s) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl).inv x) y = -s := by
  let D := Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl
  let E := Evaluation.singularEvaluation Q (TopCat.of M) 1
  have h := compactCurvePoincareDual_openStage 1 rfl U u K α hα
  have hC := h.trans ((congrArg (fun u => D.inv u) hPush).trans (map_neg D.inv.hom x))
  have he := (congrArg (fun u => E u y) hC).symm.trans hEval
  change E (-D.inv x) y = s at he
  rw [map_neg,LinearMap.neg_apply] at he
  exact neg_eq_iff_eq_neg.mp he

private theorem evaluateTwoSupportedArcs
    {X : TopCat.{0}} (L : Set X)
    (α : relativeSingularCohomology Q X Lᶜ 1)
    (p q A B : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ Lᶜ) (hq : ∀ t, q t ∈ Lᶜ)
    (hA₀ : A 0 ∈ Lᶜ) (hA₁ : A 1 ∈ Lᶜ) (hB₀ : B 0 ∈ Lᶜ) (hB₁ : B 1 ∈ Lᶜ)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) X) 1)
    (hz : z.val = periodEdge (R := ℚ) p - periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) A + periodEdge (R := ℚ) B)
    (y : (Evaluation.singularScalarChains (R := ℚ) X).homology 1)
    (hClass : ChainRepresentatives.chainClass _ 1 z = y)
    (u v : ℚ)
    (hA : relativeHomologyEvaluation Q X Lᶜ 1 α
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle A hA₀ hA₁)) = u)
    (hB : relativeHomologyEvaluation Q X Lᶜ 1 α
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle B hB₀ hB₁)) = v) :
    Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X Lᶜ 1 α) y = u+v := by
  let E := Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X Lᶜ 1 α)
  have h := relativeHomologyEvaluation_two_arcs_of_two_tails (X := X)
    Lᶜ α p q A B hp hq hA₀ hA₁ hB₀ hB₁ z hz
  exact (congrArg E hClass).symm.trans (h.trans (congrArg₂ (· + ·) hA hB))

/-- If the two positive circle arcs meet the original interval
difference at the two indicated radial axes, their contributions add
on a single compactly supported cohomology class. -/
theorem compactCurveIntervalDifference_twoEndpoint_pairing
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (a c b e : TopCat.I ⟶ TopCat.of M)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : e 0 = b 0) (k₁ : e 1 = b 1)
    (p q : TopCat.I ⟶ TopCat.of M) (A : Bool → (TopCat.I ⟶ TopCat.of M))
    (G : ∀ i, IntervalEndCrossing d hd (twoEndAxis a c i) (twoEndOther a c i) (A i))
    (hCenters : Function.Injective (fun i => (G i).P 0))
    (hSep : Disjoint (range a ∪ range c) (range p ∪ range q))
    (hMeet : ∀ i (w : TopCat.I), A i w ∈ range a ∪ range c → A i w = (G i).P 0)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)) 1)
    (hz : z.val = periodEdge (R := ℚ) p - periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) (A false) + periodEdge (R := ℚ) (A true))
    (hClass : ChainRepresentatives.chainClass _ 1 z =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) b e k₀ k₁)) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1
        (congrArg (2 * ·) hd).symm).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) b e k₀ k₁)) =
      -2 * (polarBoxOrientationScale : ℚ) := by
  subst d
  let X := TopCat.of M
  let S : Set M := range a ∪ range c
  let T : Set M := range p ∪ range q
  let F : Set M := T ∪ (range (A false) ∪ range (A true))
  let J (i : Bool) : Set M := T ∪ range (A (!i))
  let P (i : Bool) := (G i).P
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  have hT : IsClosed T := ((isCompact_range p.hom.continuous).union
    (isCompact_range q.hom.continuous)).isClosed
  have hF : IsClosed F := hT.union
    ((isCompact_range (A false).hom.continuous).union (isCompact_range (A true).hom.continuous)).isClosed
  have hJ (i : Bool) : IsClosed (J i) := hT.union (isCompact_range (A (!i)).hom.continuous).isClosed
  have hCenter (i : Bool) : P i 0 ∈ S := by
    obtain ⟨h,he⟩ := (G i).forward 0 ⟨neg_nonpos.mpr (G i).radius_pos.le,(G i).radius_pos.le⟩
    change P i 0 ∈ range a ∪ range c
    rw [← range_twoEndAxisOther a c i]
    exact Or.inl ⟨_,he.symm⟩
  have hNoCenter (i : Bool) : P i 0 ∉ J i := by
    rintro (h | ⟨w,hw⟩)
    · exact Set.disjoint_left.mp hSep (hCenter i) h
    · have hi := hMeet (!i) w (hw.symm ▸ hCenter i)
      have he : (!i) = i := hCenters (hi.symm.trans hw)
      cases i <;> contradiction
  let upper (i : Bool) := min (G i).R (min (-(G i).θ) (G i).ψ)
  have hUpper (i : Bool) : 0 < upper i := lt_min (G i).radius_pos
    (lt_min (neg_pos.mpr (G i).theta_neg) (G i).psi_pos)
  obtain ⟨R,hR,hPair⟩ := exists_disjoint_crossing_squares P
    (fun i => (G i).box (zero_mem_square (G i).radius_pos)) hCenters upper hUpper J hJ hNoCenter
  have hSub (i : Bool) : square (R i) ⊆ square (G i).R :=
    square_mono ((hR i).2.1.trans (min_le_left _ _))
  have hθR (i : Bool) : (G i).θ ≤ -(R i/2) := by
    have h : R i ≤ -(G i).θ := (hR i).2.1.trans
      ((min_le_right (G i).R _).trans (min_le_left (-(G i).θ) (G i).ψ))
    linarith only [h,(hR i).1]
  have hψR (i : Bool) : R i/2 ≤ (G i).ψ := by
    have h : R i ≤ (G i).ψ := (hR i).2.1.trans
      ((min_le_right (G i).R _).trans (min_le_right (-(G i).θ) (G i).ψ))
    linarith only [h,(hR i).1]
  have hHor (i : Bool) (v : ℝ × ℝ) (hv : v ∈ square (R i)) (h : P i v ∈ S) : v.2 = 0 := by
    change P i v ∈ range a ∪ range c at h
    rw [← range_twoEndAxisOther a c i] at h
    rcases h with h | ⟨w,hw⟩
    · exact (G i).axis v (hSub i hv) h
    · exact False.elim ((G i).avoid w ⟨v,hSub i hv,hw.symm⟩)
  have hVert (i : Bool) (v : ℝ × ℝ) (hv : v ∈ square (R i)) (h : P i v ∈ F) : v.1 = 0 := by
    have hA : P i v ∈ range (A i) := by
      have hn : P i v ∉ J i := fun h => Set.disjoint_left.mp (hR i).2.2.2 ⟨v,hv,rfl⟩ h
      rcases h with h | h | h
      · exact False.elim (hn (Or.inl h))
      · cases i
        · exact h
        · exact False.elim (hn (Or.inr h))
      · cases i
        · exact False.elim (hn (Or.inr h))
        · exact h
    obtain ⟨w,hw⟩ := hA
    rw [(G i).arc] at hw
    exact ((branchDiskCircleArc_polarCoordinates (X := X) (G i).u (G i).injective (G i).q
      (G i).q_ne (G i).q_lt (G i).θ (G i).ψ (P i) (R i)
      (fun v hv => (G i).polar v (hSub i hv)) v hv w).mp hw.symm).1
  have hMeet' : S ∩ F ⊆ ⋃ i, P i '' (Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i)) := by
    have h (i : Bool) (w : TopCat.I) (hw : A i w ∈ S) :
        A i w ∈ ⋃ i, P i '' (Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i)) := by
      have hi := (hR i).1
      exact Set.mem_iUnion.mpr ⟨i,0,⟨⟨neg_lt_zero.mpr hi,hi⟩,⟨neg_lt_zero.mpr hi,hi⟩⟩,
        (hMeet i w hw).symm⟩
    rintro v ⟨hv,hvT | ⟨w,rfl⟩ | ⟨w,rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp hSep hv hvT)
    · exact h false w hv
    · exact h true w hv
  obtain ⟨U,hU,hSectU,hUF⟩ := exists_crossing_carrier_avoiding_path_support P R (fun i => R i/2)
    (fun i => half_pos (hR i).1) (fun i => half_lt_self (hR i).1) (fun i => (hR i).2.2.1)
    hPair S F hF hHor hVert hMeet'
  let j := subspaceInclusion X (U : Set M)
  let aU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨a t,hU (Or.inl (mem_range_self t))⟩,a.hom.continuous.subtype_mk _⟩
  let cU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨c t,hU (Or.inr (mem_range_self t))⟩,c.hom.continuous.subtype_mk _⟩
  have h₀U : cU 0 = aU 0 := Subtype.ext h₀
  have h₁U : cU 1 = aU 1 := Subtype.ext h₁
  let zU := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) cU aU h₀U.symm h₁U.symm)
  have hProjAxis (i : Bool) (w : TopCat.I) : (twoEndAxis aU cU i w).val = twoEndAxis a c i w := by
    cases i <;> rfl
  have hProjOther (i : Bool) (w : TopCat.I) : (twoEndOther aU cU i w).val = twoEndOther a c i w := by
    cases i <;> rfl
  have hEnds (i : Bool) : twoEndOther aU cU i 0 = twoEndAxis aU cU i 0 ∧
      twoEndOther aU cU i 1 = twoEndAxis aU cU i 1 := by
    cases i
    · exact ⟨h₀U.symm,h₁U.symm⟩
    · change cU (affineTimePath 1 0 0) = aU (affineTimePath 1 0 0) ∧
        cU (affineTimePath 1 0 1) = aU (affineTimePath 1 0 1)
      rw [(affineTimePath_endpoint 1 0).1,(affineTimePath_endpoint 1 0).2]
      exact ⟨h₁U,h₀U⟩
  have hZ (i : Bool) : ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ)
      (twoEndAxis aU cU i) (twoEndOther aU cU i) (hEnds i).1 (hEnds i).2) = zU := by
    cases i
    · rfl
    · exact (periodPathsDifference_affineReverse aU cU h₀U h₁U (hEnds true).1
        (hEnds true).2).trans (periodPathsDifference_swap aU cU h₀U h₁U).symm
  obtain ⟨K,α,hα,_⟩ := complexCurvePoincareDual_has_compact_stage 1 (M := U) rfl zU
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
  have hLU : (L : Set M) ⊆ U := CompactSupportExcision.openSupportImage_subset (X := X) U K
  have hSquare (i : Bool) (v : ℝ × ℝ)
      (hv : v ∈ (({0} : Set ℝ) ×ˢ Ioo (-(R i/2)) (R i/2))) : v ∈ square (R i) := by
    have h₀ : v.1 = 0 := hv.1
    have h₁ := (half_lt_self (hR i).1).le
    exact ⟨by rw [h₀]; exact ⟨neg_nonpos.mpr (hR i).1.le,(hR i).1.le⟩,
      ⟨(neg_le_neg h₁).trans hv.2.1.le,hv.2.2.le.trans h₁⟩⟩
  have hNoTail (v : M) (hv : v ∈ T) : v ∉ (L : Set M) := by
    intro h
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp (hUF ⟨hLU h,Or.inl hv⟩)
    exact Set.disjoint_left.mp (hR i).2.2.2 ⟨w,hSquare i w hw,rfl⟩ (Or.inl hv)
  have hArcMem (i : Bool) (w : TopCat.I) : A i w ∈ F := by
    cases i
    · exact Or.inr (Or.inl (mem_range_self w))
    · exact Or.inr (Or.inr (mem_range_self w))
  have hEach (i : Bool) :
      ∃ (hA₀ : A i 0 ∈ (L : Set M)ᶜ) (hA₁ : A i 1 ∈ (L : Set M)ᶜ),
        relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 αM
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle (A i) hA₀ hA₁)) =
            (polarBoxOrientationScale : ℚ) := by
    have hαi := hα.trans (congrArg
      (fun x => (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv x) (hZ i).symm)
    have hCov (w : TopCat.I) (hw : A i w ∈ U) : ∃ z : strip (R i), P i z.val = A i w := by
      obtain ⟨k,z,hz,he⟩ := Set.mem_iUnion.mp (hUF ⟨hw,hArcMem i w⟩)
      have hki : k = i := by
        by_contra hn
        have hOpp : (!k) = i := by
          cases k <;> cases i <;> first | rfl | exact False.elim (hn rfl)
        exact Set.disjoint_left.mp (hR k).2.2.2 ⟨z,hSquare k z hz,he⟩
          (Or.inr ⟨w,by rw [hOpp]⟩)
      subst k
      have hz₀ : z.1 = 0 := hz.1
      exact ⟨⟨z,⟨by rw [hz₀]; exact ⟨neg_lt_zero.mpr (hR i).1,(hR i).1⟩,hz.2⟩⟩,he⟩
    exact (G i).eval_compactStage U K α (twoEndAxis aU cU i) (twoEndOther aU cU i)
      (hEnds i).1 (hEnds i).2 (hProjAxis i) (hProjOther i) hαi (R i) (hR i).1 (hSub i)
      (hR i).2.2.1 (hθR i) (hψR i) (hSectU i) hCov
  obtain ⟨hA₀,hA₁,hEval₀⟩ := hEach false
  obtain ⟨hB₀,hB₁,hEval₁⟩ := hEach true
  have hAbs := evaluateTwoSupportedArcs (X := X) (L : Set M) αM p q (A false) (A true)
    (fun w => hNoTail _ (Or.inl (mem_range_self w))) (fun w => hNoTail _ (Or.inr (mem_range_self w)))
    hA₀ hA₁ hB₀ hB₁ z hz _ hClass _ _ hEval₀ hEval₁
  have hPush : singularHomologyPushforward (R := ℚ) j 1 zU =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) c a h₀.symm h₁.symm) := by
    change singularHomologyPushforward (R := ℚ) j 1
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) cU aU h₀U.symm h₁U.symm)) = _
    rw [singularHomologyPushforward_class]
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change (singularScalarChainMap (R := ℚ) j).f 1
      (periodEdge (R := ℚ) aU - periodEdge (R := ℚ) cU) = periodEdge (R := ℚ) a - periodEdge (R := ℚ) c
    rw [map_sub,periodEdge_pushforward,periodEdge_pushforward]
    rfl
  exact (compactCurve_evaluation_of_negative_supportStage U K α zU _ _ hα
    (hPush.trans (periodPathsDifference_swap a c h₀ h₁)) _ hAbs).trans (by ring)

#print axioms compactCurveIntervalDifference_twoEndpoint_pairing
#print axioms IntervalEndCrossing.eval_negative_compactStage

end

end MumfordUpstream
