import MumfordUpstream.DisjointCurveIntersection
import OAI.AlgebraicTopology.Products.CapCompatibility
import OAI.AlgebraicTopology.Duality.Poincare.RelativeUniversalCoefficient
import OAI.AlgebraicTopology.Duality.Poincare.CanonicalCapExcisionClass
import OAI.AlgebraicGeometry.CycleClass.Thom.ExteriorCupForget

/-! A pairing of cycles carried by open subsets of a compact complex curve is
an evaluation with support in the overlap. The relative class and the
projected fundamental class use the same singular chain complex. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Products
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Thom.ExteriorCupForget.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup.Constructions
open scoped Manifold Simplicial

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat) (n : ℕ) := (Evaluation.singularScalarChains (R := ℚ) X).homology n

/-- Evaluating a relative rational class on an integral homology class
projected to the pair agrees with forgetting support on the cohomology side. -/
theorem relativeRationalHomologyEvaluation_projection (X : TopCat) (A : Set X) (n : ℕ)
    (c : relativeSingularCohomology Q X A n) (z : (integralSingularChains X).homology n) :
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X A n c
      (HomologicalComplex.homologyMap (relativeChainProjection X A) n z) =
    Evaluation.singularEvaluation Q X n (relativeCohomologyInclusion Q X A n c)
      (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) X n z) := by
  obtain ⟨c₀,rfl⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q X A) n c
  obtain ⟨z₀,rfl⟩ := ChainRepresentatives.chainClass_surjective (integralSingularChains X) n z
  change _ = Evaluation.simplicialHomologyEvaluation (TopCat.toSSet.obj X) Q n
    (HomologicalComplex.homologyMap (relativeCochainInclusion Q X A) n
      (Representatives.cochainClass _ n c₀)) _
  rw [chainClass_naturality,
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_class_class,
    RepresentativesNaturality.cochainClass_naturality,
    IntegralHomologyCoefficients.integralToScalarSingularHomology_chainClass,
    Evaluation.simplicialHomologyEvaluation_class_class]
  change RelativeCochainDual.relativeCochainIntegralDualEquiv X A n c₀.val
    ((relativeChainProjection X A).f n z₀.val) =
    ChainDual.singularDegreewiseChainDualEquiv Q X n
      ((relativeCochainInclusion Q X A).f n c₀.val)
      (IntegralCapCoefficients.integralToScalarSingular (R := ℚ) X n z₀.val)
  rw [RelativeCochainDual.relativeCochainIntegralDualEquiv_projection]
  let a := (relativeCochainInclusion Q X A).f n c₀.val
  let f : (integralSingularChains X).X n →ₗ[ℤ] RelativeCochainDual.rationalIntegralCoefficient :=
    (LinearMap.restrictScalars ℤ (ChainDual.singularDegreewiseChainDualEquiv Q X n a)).comp
      (IntegralCapCoefficients.integralToScalarSingular (R := ℚ) X n)
  have hf : RelativeCochainDual.rationalSimplicialChainDualEquiv (TopCat.toSSet.obj X) n a = f := by
    apply ChainDual.chainFunctional_ext
    intro s
    change RelativeCochainDual.rationalSimplicialChainDualEquiv (TopCat.toSSet.obj X) n a
      (ChainDual.simplexChain (R := ℤ) (TopCat.toSSet.obj X) s) =
      ChainDual.degreewiseChainDualEquiv (TopCat.toSSet.obj X) Q n a
        (IntegralCapCoefficients.integralToScalarSimplicial (R := ℚ) (TopCat.toSSet.obj X) n
          (ChainDual.simplexChain (R := ℤ) (TopCat.toSSet.obj X) s))
    rw [IntegralCapCoefficients.integralToScalarSimplicial_simplex]
    exact (RelativeCochainDual.rationalSimplicialChainDualEquiv_simplex (TopCat.toSSet.obj X) n a s).trans
      (ChainDual.degreewiseChainDualEquiv_simplex (TopCat.toSSet.obj X) Q a s).symm
  exact LinearMap.congr_fun hf z₀.val

variable (d : ℕ) (hDim : 1 + 1 = 2 * d)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]

private abbrev duality :=
  Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1 hDim

/-- A chosen compact-support stage of the open dual extends to the
ambient Poincaré dual. -/
theorem compactCurvePoincareDual_openStage
    (U : Opens M) (u : H (TopCat.of U) 1) (K : Compacts U)
    (c₀ : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (hK : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 c₀ =
      (Manifold.complexManifoldPoincareDuality d (M := U) 1 1 hDim).inv u) :
    let X := TopCat.of M
    let L := CompactSupportExcision.openSupportImage (X := X) U K
    let a := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv c₀
    relativeCohomologyInclusion Q X (L : Set M)ᶜ 1 a =
      (duality d hDim).inv
        (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := X) U) 1 u) := by
  let X := TopCat.of M
  let e := Manifold.complexManifoldPoincareDuality d (M := U) 1 1 hDim
  let E := duality d hDim (M := M)
  let c := e.inv u
  let b := CompactSupportExcision.compactSupportOpenExtension (X := X) U 1 c
  let iu := Opens.inclusion' (X := X) U
  have hD : ComplexManifoldCap.complexManifoldCompactSupportCap d (M := U) 1 1 hDim c = u :=
    ConcreteCategory.congr_hom e.inv_hom_id u
  have hExt := (CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply d U 1 1 hDim c).trans
    (congrArg (singularHomologyPushforward (R := ℚ) iu 1) hD)
  have hEq :
      E.inv (singularHomologyPushforward (R := ℚ) iu 1 u) =
        CompactSupportCohomology.compactSupportedCohomologyForget Q X 1 b := by
    apply E.toLinearEquiv.injective
    change E.hom (E.inv _) = E.hom _
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    have h := ConcreteCategory.congr_hom (CompactMeaning.compactSupportCap_eq_ordinaryCap
      d (M := M) 1 1 hDim) b
    rw [CompactSupportCohomology.compactSupportedCohomologyIso_hom] at h
    exact hExt.symm.trans h.symm
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let a : relativeSingularCohomology Q X (L : Set M)ᶜ 1 :=
    (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv c₀
  have hEncode : b = CompactSupportCohomology.compactSupportCohomologyι Q X L 1 a := by
    have h := ConcreteCategory.congr_hom
      (CompactSupportExcision.compactSupportCohomologyι_openExtension (X := X) U K 1) c₀
    change CompactSupportExcision.compactSupportOpenExtension (X := X) U 1
      (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 c₀) = _
      at h
    rw [hK] at h
    exact h
  change relativeCohomologyInclusion Q X (L : Set M)ᶜ 1 a = _
  rw [hEq, hEncode]
  exact (ConcreteCategory.congr_hom
    (CompactSupportCohomology.compactSupportCohomologyι_forget Q X L 1) a).symm

/-- The Poincaré dual of a class coming from an open subset has a lift with
support in a compact subset of that open. -/
theorem compactCurvePoincareDual_exists_open_support
    (U : Opens M) (u : H (TopCat.of U) 1) :
    ∃ (K : Compacts M) (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ 1),
      (K : Set M) ⊆ U ∧
      relativeCohomologyInclusion Q (TopCat.of M) (K : Set M)ᶜ 1 a =
        (duality d hDim).inv
          (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u) := by
  let X := TopCat.of M
  let c := (Manifold.complexManifoldPoincareDuality d (M := U) 1 1 hDim).inv u
  obtain ⟨K,c₀,hK⟩ := CompactSupportColimit.compactSupportedCohomology_exists_stage Q
    (TopCat.of U) 1 c
  exact ⟨CompactSupportExcision.openSupportImage (X := X) U K,
    (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv c₀,
    CompactSupportExcision.openSupportImage_subset (X := X) U K,
    compactCurvePoincareDual_openStage d hDim U u K c₀ hK⟩

/-- The intersection of classes carried by two opens is the evaluation of
their supported cup product on the restriction of the fundamental class.
The cup is supported on the intersection of the two compact supports. -/
theorem compactCurveIntersection_supported_cup
    (U V : Opens M) (u : H (TopCat.of U) 1) (v : H (TopCat.of V) 1) :
    ∃ (K L : Compacts M)
      (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ 1)
      (b : relativeSingularCohomology Q (TopCat.of M) (L : Set M)ᶜ 1),
      (K : Set M) ⊆ U ∧ (L : Set M) ⊆ V ∧
      Evaluation.singularEvaluation Q (TopCat.of M) 1
        ((duality d hDim).inv
          (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u))
        (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) V) 1 v) =
      RelativeUniversalCoefficient.relativeRationalHomologyEvaluation (TopCat.of M)
        ((L : Set M)ᶜ ∪ (K : Set M)ᶜ) 2
        (twoSupportCohomologyCup (TopCat.of M) (L : Set M)ᶜ (K : Set M)ᶜ
          L.isCompact.isClosed.isOpen_compl K.isCompact.isClosed.isOpen_compl 1 1 b a)
        (HomologicalComplex.homologyMap
          (relativeChainProjection (TopCat.of M) ((L : Set M)ᶜ ∪ (K : Set M)ᶜ)) 2
          (CompactMeaning.complexFundamentalClassInDegree d (M := M) 2 hDim)) := by
  obtain ⟨K,a,hK,ha⟩ := compactCurvePoincareDual_exists_open_support d hDim U u
  obtain ⟨L,b,hL,hb⟩ := compactCurvePoincareDual_exists_open_support d hDim V v
  refine ⟨K,L,a,b,hK,hL,?_⟩
  rw [relativeRationalHomologyEvaluation_projection,
    twoSupportCup_forget (TopCat.of M) (L : Set M)ᶜ (K : Set M)ᶜ
      L.isCompact.isClosed.isOpen_compl K.isCompact.isClosed.isOpen_compl 1 1 b a, ha, hb]
  let E := duality d hDim (M := M)
  let z := CompactMeaning.complexFundamentalClassInDegree d (M := M) 2 hDim
  let zQ := IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (TopCat.of M) 2 z
  let v' := singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) V) 1 v
  let u' := singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u
  rw [CapCompatibility.singularCohomologyCup_evaluation_cap (TopCat.of M) 1 1
    (E.inv v') (E.inv u') zQ]
  exact congrArg (Evaluation.singularEvaluation Q (TopCat.of M) 1 (E.inv u'))
    (ConcreteCategory.congr_hom E.inv_hom_id v').symm

open OAI.AlgebraicGeometry.CycleClass.Geometric

omit [SecondCountableTopology M] in
/-- Restricting the ordinary fundamental class to a compact support gives
its canonical complex fundamental class with support. -/
theorem compactComplexFundamentalClass_projection
    (n : ℕ) (hn : n = 2 * d) (K : Compacts M) :
    HomologicalComplex.homologyMap (relativeChainProjection (TopCat.of M) (K : Set M)ᶜ) n
      (CompactMeaning.complexFundamentalClassInDegree d (M := M) n hn) =
    ComplexManifoldCap.complexCompactClassInDegree d (M := M) n hn K := by
  let X := TopCat.of M
  let h : K ≤ (⊤ : Compacts M) := le_top
  let R := CompactSupportAssembly.Cycles.homologyWithSupportRestriction X h n
  have hp : HomologicalComplex.homologyMap
      (relativeChainProjection X (Set.univ : Set M)ᶜ) n ≫ R =
      HomologicalComplex.homologyMap (relativeChainProjection X (K : Set M)ᶜ) n := by
    dsimp only [R, CompactSupportAssembly.Cycles.homologyWithSupportRestriction]
    rw [← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f n)
      (HomologyWithSupports.Cycles.relativeSubsetChainMap_projection X
        (Set.compl_subset_compl.mpr (Set.subset_univ (K : Set M))))
  have hfund := CompactMeaning.complexFundamentalClassInDegree_projection d (M := M) n hn
  have hres := ComplexManifoldCap.complexCompactClassInDegree_restriction d (M := M) n hn h
  rw [← hp, ConcreteCategory.comp_apply, hfund]
  exact hres

omit [SecondCountableTopology M] in
/-- In an open neighborhood of the support, one obtains the same evaluation
using the pullback of the relative class and the intrinsic orientation class. -/
theorem compactComplexTopEvaluation_open
    (n : ℕ) (hn : n = 2 * d) (W : Opens M) (K : Compacts M) (hKW : (K : Set M) ⊆ W)
    (c : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ n) :
    let f := subspaceInclusion (TopCat.of M) (W : Set M)
    let K' : Compacts W := ⟨f ⁻¹' (K : Set M),
      CompactSupportExcision.Cycles.compactSupport_preimage_isCompact (TopCat.of M) (W : Set M)
        (K : Set M) K.isCompact hKW⟩
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation (TopCat.of W)
      (f ⁻¹' (K : Set M)ᶜ) n
      (HomologicalComplex.homologyMap
        (relativeSingularCochainsMap Q f (fun _ hx => hx)) n c)
      (ComplexManifoldCap.complexCompactClassInDegree d (M := W) n hn K') =
    Evaluation.singularEvaluation Q (TopCat.of M) n
      (relativeCohomologyInclusion Q (TopCat.of M) (K : Set M)ᶜ n c)
      (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (TopCat.of M) n
        (CompactMeaning.complexFundamentalClassInDegree d (M := M) n hn)) := by
  let X := TopCat.of M
  let f := subspaceInclusion X (W : Set M)
  let K' : Compacts W := ⟨f ⁻¹' (K : Set M),
    CompactSupportExcision.Cycles.compactSupport_preimage_isCompact X (W : Set M)
      (K : Set M) K.isCompact hKW⟩
  let z' := ComplexManifoldCap.complexCompactClassInDegree d (M := W) n hn K'
  let h : Set.MapsTo f (f ⁻¹' (K : Set M)ᶜ) (K : Set M)ᶜ := fun _ hx => hx
  have hOpen := CanonicalCapExcisionClass.complexCompactClassInDegree_openExcision_hom
    d W (K : Set M) K.isCompact hKW n hn
  rw [CompactSupportExcision.Cycles.compactSupportExcisionHomologyIso_hom] at hOpen
  rw [← relativeRationalHomologyEvaluation_projection, compactComplexFundamentalClass_projection d n hn]
  exact (RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_naturality f h n c z').trans
    (congrArg (RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (K : Set M)ᶜ n c) hOpen)

private theorem relativeCohomologyInclusion_cast (X : TopCat) {A B : Set X} (e : A = B)
    (n : ℕ) (c : relativeSingularCohomology Q X A n) :
    relativeCohomologyInclusion Q X B n
      (cast (congrArg (fun S : Set X => ↥(relativeSingularCohomology Q X S n)) e) c) =
    relativeCohomologyInclusion Q X A n c := by
  subst B
  rfl

/-- The relative cup of two classes with compact supports, written using
the complement of their intersection. -/
def compactSupportIntersectionCup (X : TopCat) [T2Space X] (K L : Compacts X)
    (a : relativeSingularCohomology Q X (K : Set X)ᶜ 1)
    (b : relativeSingularCohomology Q X (L : Set X)ᶜ 1) :
    relativeSingularCohomology Q X ((K : Set X) ∩ (L : Set X))ᶜ 2 :=
  cast (congrArg (fun S : Set X => ↥(relativeSingularCohomology Q X S 2))
    (Set.compl_inter (K : Set X) (L : Set X)).symm)
    (twoSupportCohomologyCup X (K : Set X)ᶜ (L : Set X)ᶜ
    K.isCompact.isClosed.isOpen_compl L.isCompact.isClosed.isOpen_compl 1 1 a b
    )

/-- If the two carrying opens overlap within a smaller open, the
intersection is computed on that smaller open with its own orientation
class. The class evaluated there is the restriction of the supported cup. -/
theorem compactCurveIntersection_eval_in_open
    (U V W : Opens M) (hUV : (U : Set M) ∩ (V : Set M) ⊆ W)
    (u : H (TopCat.of U) 1) (v : H (TopCat.of V) 1) :
    ∃ (K L : Compacts M)
      (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ 1)
      (b : relativeSingularCohomology Q (TopCat.of M) (L : Set M)ᶜ 1)
      (hK : (K : Set M) ⊆ U) (hL : (L : Set M) ⊆ V),
      let f := subspaceInclusion (TopCat.of M) (W : Set M)
      let I : Set M := (L : Set M) ∩ (K : Set M)
      let hI : IsCompact I := L.isCompact.inter_right K.isCompact.isClosed
      let I' : Compacts W := ⟨f ⁻¹' I,
        CompactSupportExcision.Cycles.compactSupport_preimage_isCompact (TopCat.of M) (W : Set M)
          I hI (fun _ hx => hUV ⟨hK hx.2, hL hx.1⟩)⟩
      Evaluation.singularEvaluation Q (TopCat.of M) 1
        ((duality d hDim).inv
          (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u))
        (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) V) 1 v) =
      RelativeUniversalCoefficient.relativeRationalHomologyEvaluation (TopCat.of W) (f ⁻¹' Iᶜ) 2
        (HomologicalComplex.homologyMap
          (relativeSingularCochainsMap Q f (fun _ hx => hx)) 2
          (compactSupportIntersectionCup (TopCat.of M) L K b a))
        (ComplexManifoldCap.complexCompactClassInDegree d (M := W) 2 hDim I') := by
  obtain ⟨K,L,a,b,hK,hL,h⟩ := compactCurveIntersection_supported_cup d hDim U V u v
  refine ⟨K,L,a,b,hK,hL,?_⟩
  let X := TopCat.of M
  let I : Compacts M := ⟨(L : Set M) ∩ (K : Set M), L.isCompact.inter_right K.isCompact.isClosed⟩
  have hIW : (I : Set M) ⊆ W := fun _ hx => hUV ⟨hK hx.2, hL hx.1⟩
  have hOpen := compactComplexTopEvaluation_open d 2 hDim W I hIW
    (compactSupportIntersectionCup X L K b a)
  refine (?_ : _ = _).trans hOpen.symm
  rw [relativeRationalHomologyEvaluation_projection] at h
  refine h.trans (congrArg (fun c => Evaluation.singularEvaluation Q X 2 c
    (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) X 2
      (CompactMeaning.complexFundamentalClassInDegree d (M := M) 2 hDim))) ?_)
  change _ = relativeCohomologyInclusion Q X ((L : Set M) ∩ (K : Set M))ᶜ 2
    (compactSupportIntersectionCup X L K b a)
  exact (relativeCohomologyInclusion_cast X (Set.compl_inter (L : Set M) (K : Set M)).symm 2
    (twoSupportCohomologyCup X (L : Set M)ᶜ (K : Set M)ᶜ
      L.isCompact.isClosed.isOpen_compl K.isCompact.isClosed.isOpen_compl 1 1 b a)).symm

#print axioms relativeRationalHomologyEvaluation_projection
#print axioms compactCurveIntersection_supported_cup
#print axioms compactComplexTopEvaluation_open
#print axioms compactCurveIntersection_eval_in_open

end

end MumfordUpstream
