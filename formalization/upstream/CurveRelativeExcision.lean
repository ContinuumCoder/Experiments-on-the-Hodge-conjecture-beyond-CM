import MumfordUpstream.LocalizedCurveIntersection
import OAI.AlgebraicGeometry.CycleClass.Geometric.RationalRelativeHomology
import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeUniversalCoefficientNaturality

/-! The intersection of two classes on a compact curve can be computed
on a relative degree-one class in their overlap. This formulation uses
the same rational quotient of singular chains as the interval paths. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat) (n : ℕ) := (Evaluation.singularScalarChains (R := ℚ) X).homology n

/-- The inclusion of the first open in a binary cover gives excision
for the actual rational relative chain complex. -/
theorem rationalRelativeCoverHomology_isIso (X : TopCat) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (relativeScalarChainsMap ℚ (subspaceInclusion X U)
        (A := (subspaceInclusion X U) ⁻¹' A) (B := A) (fun _ hx => hx)) n) := by
  let f := subspaceInclusion X U
  let h : Set.MapsTo f (f ⁻¹' A) A := fun _ hx => hx
  let e := LocalExcision.Cycles.relativeCoverHomologyIso X U A hU hA hcover n
  let F := RationalScalarExtension.Cycles.rationalizeModules
  let e₁ := RationalRelativeHomology.Cycles.rationalRelativeHomologyIso (TopCat.of U) (f ⁻¹' A) n
  let e₂ := RationalRelativeHomology.Cycles.rationalRelativeHomologyIso X A n
  let g := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f h) n
  let E := e₁ ≪≫ F.mapIso e ≪≫ e₂.symm
  have hNat := RationalRelativeHomology.Cycles.rationalRelativeHomologyIso_hom_naturality f h n
  change g ≫ e₂.hom = e₁.hom ≫ F.map e.hom at hNat
  have heq : g = E.hom := by
    apply (cancel_mono e₂.hom).mp
    rw [hNat]
    change e₁.hom ≫ F.map e.hom = (e₁.hom ≫ F.map e.hom) ≫ e₂.inv ≫ e₂.hom
    rw [Category.assoc, e₂.inv_hom_id, Category.comp_id]
  change IsIso g
  rw [heq]
  infer_instance

/-- Relative rational homology evaluation is compatible with projection
of an ordinary rational homology class. -/
theorem relativeHomologyEvaluation_projection (X : TopCat) (A : Set X) (n : ℕ)
    (c : relativeSingularCohomology Q X A n) (z : H X n) :
    relativeHomologyEvaluation Q X A n c
      (HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ X A) n z) =
    Evaluation.singularEvaluation Q X n (relativeCohomologyInclusion Q X A n c) z := by
  obtain ⟨c₀,rfl⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q X A) n c
  obtain ⟨z₀,rfl⟩ := ChainRepresentatives.chainClass_surjective (Evaluation.singularScalarChains (R := ℚ) X) n z
  change _ = Evaluation.simplicialHomologyEvaluation (TopCat.toSSet.obj X) Q n
    (HomologicalComplex.homologyMap (relativeCochainInclusion Q X A) n
      (Representatives.cochainClass _ n c₀)) _
  rw [chainClass_naturality, relativeHomologyEvaluation_class_class,
    RepresentativesNaturality.cochainClass_naturality, Evaluation.simplicialHomologyEvaluation_class_class]
  exact relativeDegreewiseChainDualEquiv_projection Q X A n c₀.val z₀.val

variable (d : ℕ) (hDim : 1 + 1 = 2 * d)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]

private abbrev duality :=
  Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1 hDim

/-- The intersection can be evaluated on any neighborhood inside the
second open containing the overlap. Its relative class is the excision
preimage of that second cycle. The cohomology class is the restriction of
a supported lift of the first cycle's Poincaré dual. -/
theorem compactCurveIntersection_relative_on_overlap
    (U V : Opens M) (W : Opens V) (hW : ∀ x : V, x.val ∈ U → x ∈ W)
    (u : H (TopCat.of U) 1) (v : H (TopCat.of V) 1) :
    ∃ (K : Compacts M) (c : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ 1),
      (K : Set M) ⊆ U ∧
      (relativeCohomologyInclusion Q (TopCat.of M) (K : Set M)ᶜ 1 c =
        (duality d hDim).inv
          (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u)) ∧
      let f := subspaceInclusion (TopCat.of M) (V : Set M)
      let g := subspaceInclusion (TopCat.of V) (W : Set V)
      let A : Set V := f ⁻¹' (K : Set M)ᶜ
      ∃ z : relativeScalarHomology ℚ (TopCat.of W) (g ⁻¹' A) 1,
        HomologicalComplex.homologyMap
          (relativeScalarChainsMap ℚ g (A := g ⁻¹' A) (B := A) (fun _ hx => hx)) 1 z =
          HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of V) A) 1 v ∧
        relativeHomologyEvaluation Q (TopCat.of W) (g ⁻¹' A) 1
          (relativeSingularCohomologyMap Q g (A := g ⁻¹' A) (B := A) (fun _ hx => hx) 1
            (relativeSingularCohomologyMap Q f (A := A) (B := (K : Set M)ᶜ) (fun _ hx => hx) 1 c)) z =
        Evaluation.singularEvaluation Q (TopCat.of M) 1
          ((duality d hDim).inv
            (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u))
          (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) V) 1 v) := by
  obtain ⟨K,c,hK,hc⟩ := compactCurvePoincareDual_exists_open_support d hDim U u
  refine ⟨K,c,hK,hc,?_⟩
  let X := TopCat.of M
  let f := subspaceInclusion X (V : Set M)
  let g := subspaceInclusion (TopCat.of V) (W : Set V)
  let A : Set V := f ⁻¹' (K : Set M)ᶜ
  let hf : Set.MapsTo f A (K : Set M)ᶜ := fun _ hx => hx
  let hg : Set.MapsTo g (g ⁻¹' A) A := fun _ hx => hx
  let G := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ g hg) 1
  have hA : IsOpen A := K.isCompact.isClosed.isOpen_compl.preimage (ContinuousMap.continuous f.hom)
  have hcover : (W : Set V) ∪ A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ (K : Set M)
    · exact Or.inl (hW x (hK hx))
    · exact Or.inr hx
  have : IsIso G := rationalRelativeCoverHomology_isIso (TopCat.of V) (W : Set V) A W.isOpen hA hcover 1
  let zp := HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of V) A) 1 v
  let z := inv G zp
  have hz : G z = zp := by
    change G (inv G zp) = zp
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  refine ⟨z,hz,?_⟩
  let cV := relativeSingularCohomologyMap Q f hf 1 c
  have hNat := RelativeUniversalCoefficientNaturality.Cycles.relativeHomologyEvaluation_naturality Q g hg 1 cV z
  change _ = relativeHomologyEvaluation Q (TopCat.of V) A 1 cV (G z) at hNat
  rw [hz] at hNat
  change _ = relativeHomologyEvaluation Q (TopCat.of V) A 1 cV
    (HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of V) A) 1 v) at hNat
  rw [relativeHomologyEvaluation_projection] at hNat
  have hp := congrArg (fun F => HomologicalComplex.homologyMap F 1)
    (relativeCochainInclusion_naturality Q f hf)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hp
  have hp' :
      relativeCohomologyInclusion Q (TopCat.of V) A 1 cV =
      (HomologicalComplex.homologyMap (Functor.singularPullback Q f) 1)
        (relativeCohomologyInclusion Q X (K : Set M)ᶜ 1 c) :=
    ConcreteCategory.congr_hom hp c
  rw [hp'] at hNat
  have hEval := singularEvaluation_naturality Q f 1
    (relativeCohomologyInclusion Q X (K : Set M)ᶜ 1 c) v
  exact hNat.trans (hEval.trans (congrArg
    (fun a => Evaluation.singularEvaluation Q X 1 a (singularHomologyPushforward (R := ℚ) f 1 v)) hc))

#print axioms rationalRelativeCoverHomology_isIso
#print axioms relativeHomologyEvaluation_projection
#print axioms compactCurveIntersection_relative_on_overlap

end

end MumfordUpstream
