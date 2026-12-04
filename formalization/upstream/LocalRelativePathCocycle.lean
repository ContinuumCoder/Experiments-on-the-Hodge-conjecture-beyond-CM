import MumfordUpstream.PeriodIntervalChainNaturality
import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! A function constant on paths in the complement of a support
determines a relative cocycle. On a crossing path, the cocycle measures
the change of the function between its endpoints. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

private def pointFunctionCochain (X : TopCat) (χ : X → ℚ) : (Basic.singularCochains Q X).X 0 :=
  (ChainDual.singularDegreewiseChainDualEquiv Q X 0).symm
    (ChainDual.chainFunctionalOfFunction (TopCat.toSSet.obj X) Q 0
      (fun s => χ (TopCat.toSSetObj₀Equiv s)))

private def pointCochainValue (X : TopCat) (f : (Basic.singularCochains Q X).X 0) (x : X) : ℚ :=
  ChainDual.singularDegreewiseChainDualEquiv Q X 0 f
    (ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x))

private theorem pointCochainValue_function (X : TopCat) (χ : X → ℚ) (x : X) :
    pointCochainValue X (pointFunctionCochain X χ) x = χ x := by
  unfold pointCochainValue pointFunctionCochain
  rw [LinearEquiv.apply_symm_apply]
  exact (ChainDual.chainFunctionalOfFunction_simplex (TopCat.toSSet.obj X) Q 0
    (fun s => χ (TopCat.toSSetObj₀Equiv s)) (TopCat.toSSetObj₀Equiv.symm x)).trans
    (congrArg χ (TopCat.toSSetObj₀Equiv.apply_symm_apply x))

private theorem pointCochain_coboundary_eval (X : TopCat)
    (f : (Basic.singularCochains Q X).X 0) (p : TopCat.I ⟶ X) :
    ChainDual.singularDegreewiseChainDualEquiv Q X 1
      ((Basic.singularCochains Q X).d 0 1 f)
      (periodEdge (R := ℚ) p) = pointCochainValue X f (p 1) - pointCochainValue X f (p 0) := by
  change ChainDual.degreewiseChainDualEquiv (TopCat.toSSet.obj X) Q (0 + 1) _ _ = _
  rw [ChainDual.chainCochainPairing_coboundary, periodEdge_boundary, map_sub]
  rfl

private theorem pointFunctionCochain_coboundary_eval (X : TopCat) (χ : X → ℚ) (p : TopCat.I ⟶ X) :
    ChainDual.singularDegreewiseChainDualEquiv Q X 1
      ((Basic.singularCochains Q X).d 0 1 (pointFunctionCochain X χ))
      (periodEdge (R := ℚ) p) = χ (p 1) - χ (p 0) := by
  rw [pointCochain_coboundary_eval, pointCochainValue_function, pointCochainValue_function]

/-- The relative cocycle obtained from a function with no variation along
paths in the complementary subspace has the stated value on every
projected path, including paths that cross the support. -/
theorem exists_relativePathCocycle (X : TopCat) (A : Set X) (χ : X → ℚ)
    (hχ : ∀ p : TopCat.I ⟶ TopCat.of A, χ (p 1).val = χ (p 0).val) :
    ∃ c : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1,
      ∀ p : TopCat.I ⟶ X,
        relativeDegreewiseChainDualEquiv Q X A 1 c.val
          ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p)) =
        χ (p 1) - χ (p 0) := by
  let f := pointFunctionCochain X χ
  let df := (Basic.singularCochains Q X).d 0 1 f
  have hKer : df ∈ LinearMap.ker ((subspaceCochainRestriction Q X A).f 1).hom := by
    rw [LinearMap.mem_ker]
    apply (ChainDual.singularDegreewiseChainDualEquiv Q (TopCat.of A) 1).injective
    rw [map_zero, singularDegreewiseChainDualEquiv_restriction]
    apply ChainDual.chainFunctional_ext
    intro s
    let q : TopCat.I ⟶ TopCat.of A := TopCat.toSSetObj₁Equiv s
    have hs : TopCat.toSSetObj₁Equiv.symm q = s := TopCat.toSSetObj₁Equiv.symm_apply_apply s
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← hs]
    change (ChainDual.singularDegreewiseChainDualEquiv Q X 1 df)
      ((singularScalarChainMap (R := ℚ) (subspaceInclusion X A)).f 1
        (periodEdge (R := ℚ) q)) = 0
    rw [periodEdge_pushforward, pointFunctionCochain_coboundary_eval]
    exact sub_eq_zero.mpr (hχ q)
  rw [← relativeCochainInclusion_range] at hKer
  obtain ⟨c,hc⟩ := hKer
  let ι := relativeCochainInclusion Q X A
  have hclosed : c ∈ Representatives.cochainCocycles (relativeSingularCochains Q X A) 1 := by
    rw [Representatives.mem_cochainCocycles_iff]
    apply (ModuleCat.mono_iff_injective (ι.f 2)).mp
      (relativeCochainSequence_degreewiseShortExact Q X A 2).mono_f
    have hcomm := ConcreteCategory.congr_hom (ι.comm 1 2) c
    simp only [ConcreteCategory.comp_apply] at hcomm
    change (ι.f 2) ((relativeSingularCochains Q X A).d 1 2 c) = _
    rw [map_zero, ← hcomm]
    change (Basic.singularCochains Q X).d 1 2 ((ι.f 1).hom c) = 0
    rw [hc]
    dsimp only [df]
    have hz := ConcreteCategory.congr_hom ((Basic.singularCochains Q X).d_comp_d 0 1 2) f
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
    exact hz
  refine ⟨⟨c,hclosed⟩, ?_⟩
  intro p
  rw [relativeDegreewiseChainDualEquiv_projection]
  change ChainDual.singularDegreewiseChainDualEquiv Q X 1 ((ι.f 1).hom c)
    (periodEdge (R := ℚ) p) = _
  rw [hc]
  exact pointFunctionCochain_coboundary_eval X χ p

/-- In a contractible crossing neighborhood every relative degree-one
cocycle has an endpoint formula, with potential constant along all paths
that avoid its support. -/
theorem relativePathCocycle_exists_potential (X : TopCat) [ContractibleSpace X] (A : Set X)
    (c : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1) :
    ∃ χ : X → ℚ,
      (∀ p : TopCat.I ⟶ TopCat.of A, χ (p 1).val = χ (p 0).val) ∧
      ∀ p : TopCat.I ⟶ X,
        relativeDegreewiseChainDualEquiv Q X A 1 c.val
          ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p)) =
        χ (p 1) - χ (p 0) := by
  let C := Basic.singularCochains Q X
  let a := RepresentativesNaturality.cochainCocycleMap (relativeCochainInclusion Q X A) 1 c
  have ha : Representatives.cochainClass C 1 a = Representatives.cochainClass C 1 0 := by
    rw [map_zero]
    exact Contractible.singularCohomology_eq_zero_of_contractible Q X 1 (by decide) _
  obtain ⟨f,hf⟩ := (Representatives.cochainClass_eq_iff_exists_succ C 0 a 0).mp ha
  change C.d 0 1 f = a.val - 0 at hf
  rw [sub_zero] at hf
  let χ := pointCochainValue X f
  have hχ (p : TopCat.I ⟶ X) :
      relativeDegreewiseChainDualEquiv Q X A 1 c.val
        ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p)) =
      χ (p 1) - χ (p 0) := by
    rw [relativeDegreewiseChainDualEquiv_projection]
    change ChainDual.singularDegreewiseChainDualEquiv Q X 1 a.val (periodEdge (R := ℚ) p) = _
    rw [← hf]
    exact pointCochain_coboundary_eval X f p
  refine ⟨χ, ?_, hχ⟩
  intro p
  apply sub_eq_zero.mp
  change χ ((p ≫ subspaceInclusion X A) 1) - χ ((p ≫ subspaceInclusion X A) 0) = 0
  rw [← hχ (p ≫ subspaceInclusion X A), relativeDegreewiseChainDualEquiv_projection]
  have hvanish := LinearMap.congr_fun (relativeCochainAbsoluteDual_comp_subspace Q X A 1 c.val)
    (periodEdge (R := ℚ) p)
  change (ChainDual.singularDegreewiseChainDualEquiv Q X 1
    ((relativeCochainInclusion Q X A).f 1 c.val))
    ((singularScalarChainMap (R := ℚ) (subspaceInclusion X A)).f 1 (periodEdge (R := ℚ) p)) = 0 at hvanish
  rw [periodEdge_pushforward] at hvanish
  exact hvanish

/-- The endpoint formula also evaluates the homology class of a weighted
collection of paths that forms a cycle modulo the complementary subspace. -/
theorem relativePathCocycle_weighted_path_evaluation
    (X : TopCat) [ContractibleSpace X] (A : Set X)
    (c : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1) :
    ∃ χ : X → ℚ,
      (∀ p : TopCat.I ⟶ TopCat.of A, χ (p 1).val = χ (p 0).val) ∧
      ∀ {ι : Type} (I : Finset ι) (paths : ι → (TopCat.I ⟶ X)) (w : ι → ℚ)
        (h : (relativeScalarChainProjection ℚ X A).f 1
            (∑ i ∈ I, w i • periodEdge (R := ℚ) (paths i)) ∈
          ChainRepresentatives.chainCycles (relativeScalarChains ℚ X A) 1),
        relativeHomologyEvaluation Q X A 1 (Representatives.cochainClass _ 1 c)
          (ChainRepresentatives.chainClass _ 1 ⟨_,h⟩) =
        ∑ i ∈ I, w i * (χ (paths i 1) - χ (paths i 0)) := by
  obtain ⟨χ,hA,hχ⟩ := relativePathCocycle_exists_potential X A c
  refine ⟨χ,hA,?_⟩
  intro ι I paths w h
  rw [relativeHomologyEvaluation_class_class]
  change relativeDegreewiseChainDualEquiv Q X A 1 c.val
    (((relativeScalarChainProjection ℚ X A).f 1).hom
      (∑ i ∈ I, w i • periodEdge (R := ℚ) (paths i))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, smul_eq_mul]
  exact congrArg (fun x : ℚ => w i * x) (hχ (paths i))

/-- In a contractible open cut into two path-connected parts by a wall,
the relative cohomology class is determined by evaluation on a path
joining the two parts. The condition on the complement specifies the
parts by their path endpoints. -/
theorem relativeWallClass_eq_of_crossing_evaluation
    (X : TopCat) [ContractibleSpace X] (A : Set X)
    (t : TopCat.I ⟶ X)
    (hparts : ∀ x : A, ∃ p : TopCat.I ⟶ TopCat.of A,
      p 0 = x ∧ ((p 1).val = t 0 ∨ (p 1).val = t 1))
    (a b : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1)
    (hvalue : relativeDegreewiseChainDualEquiv Q X A 1 a.val
        ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) =
      relativeDegreewiseChainDualEquiv Q X A 1 b.val
        ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t))) :
    Representatives.cochainClass _ 1 a = Representatives.cochainClass _ 1 b := by
  let C := relativeSingularCochains Q X A
  let D := Basic.singularCochains Q X
  let j := relativeCochainInclusion Q X A
  let c : Representatives.cochainCocycles C 1 := a - b
  obtain ⟨χ,hA,hχ⟩ := relativePathCocycle_exists_potential X A c
  have hSame : χ (t 1) = χ (t 0) := by
    apply sub_eq_zero.mp
    rw [← hχ t]
    change relativeDegreewiseChainDualEquiv Q X A 1 (a.val - b.val)
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) = 0
    rw [map_sub, LinearMap.sub_apply, hvalue, sub_self]
  let ψ (x : X) := χ x - χ (t 0)
  have hψ (x : A) : ψ x.val = 0 := by
    obtain ⟨p,h₀,h₁⟩ := hparts x
    change χ x.val - χ (t 0) = 0
    rw [← h₀, ← hA p]
    rcases h₁ with h | h
    · rw [h, sub_self]
    · rw [h, hSame, sub_self]
  let g := pointFunctionCochain X ψ
  have hg : g ∈ LinearMap.ker ((subspaceCochainRestriction Q X A).f 0).hom := by
    rw [LinearMap.mem_ker]
    apply (ChainDual.singularDegreewiseChainDualEquiv Q (TopCat.of A) 0).injective
    rw [map_zero, singularDegreewiseChainDualEquiv_restriction]
    apply ChainDual.chainFunctional_ext
    intro s
    let x : A := TopCat.toSSetObj₀Equiv s
    have hx : TopCat.toSSetObj₀Equiv.symm x = s := TopCat.toSSetObj₀Equiv.symm_apply_apply s
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← hx]
    change ChainDual.singularDegreewiseChainDualEquiv Q X 0 g
      ((simplicialScalarChainMap (R := ℚ) (TopCat.toSSet.map (subspaceInclusion X A))).f 0
        (ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj (TopCat.of A))
          (TopCat.toSSetObj₀Equiv.symm x))) = 0
    rw [simplicialScalarChainMap_simplex]
    change pointCochainValue X g x.val = 0
    rw [pointCochainValue_function]
    exact hψ x
  rw [← relativeCochainInclusion_range] at hg
  obtain ⟨g₀,hg₀⟩ := hg
  apply (Representatives.cochainClass_eq_iff_exists_succ C 0 a b).mpr
  refine ⟨g₀,?_⟩
  apply (relativeCochainAbsoluteDual_injective Q X A 1)
  apply ChainDual.chainFunctional_ext
  intro s
  let p : TopCat.I ⟶ X := TopCat.toSSetObj₁Equiv s
  have hp : TopCat.toSSetObj₁Equiv.symm p = s := TopCat.toSSetObj₁Equiv.symm_apply_apply s
  rw [← hp]
  change ChainDual.singularDegreewiseChainDualEquiv Q X 1 ((j.f 1) (C.d 0 1 g₀))
    (periodEdge (R := ℚ) p) =
    ChainDual.singularDegreewiseChainDualEquiv Q X 1 ((j.f 1) c.val)
      (periodEdge (R := ℚ) p)
  have hcomm := ConcreteCategory.congr_hom (j.comm 0 1) g₀
  simp only [ConcreteCategory.comp_apply] at hcomm
  rw [← hcomm]
  change ChainDual.singularDegreewiseChainDualEquiv Q X 1 (D.d 0 1 ((j.f 0).hom g₀))
    (periodEdge (R := ℚ) p) = _
  rw [hg₀, pointFunctionCochain_coboundary_eval]
  have hval := hχ p
  rw [relativeDegreewiseChainDualEquiv_projection] at hval
  rw [hval]
  change (χ (p 1) - χ (t 0)) - (χ (p 0) - χ (t 0)) = χ (p 1) - χ (p 0)
  ring

/-- The pullback of a relative cocycle evaluates on a projected edge
by evaluating the original cocycle on the image edge. -/
theorem relativePathCocycle_pullback_evaluation
    {X Y : TopCat} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (c : Representatives.cochainCocycles (relativeSingularCochains Q Y B) 1)
    (p : TopCat.I ⟶ X) :
    relativeDegreewiseChainDualEquiv Q X A 1
      (RepresentativesNaturality.cochainCocycleMap (relativeSingularCochainsMap Q f hf) 1 c).val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p)) =
    relativeDegreewiseChainDualEquiv Q Y B 1 c.val
      ((relativeScalarChainProjection ℚ Y B).f 1 (periodEdge (R := ℚ) (p ≫ f))) := by
  rw [relativeDegreewiseChainDualEquiv_projection Q X A 1,
    relativeDegreewiseChainDualEquiv_projection Q Y B 1]
  have hIncl := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (relativeCochainInclusion_naturality Q f hf) 1) c.val
  change ((relativeSingularCochainsMap Q f hf).f 1 ≫ (relativeCochainInclusion Q X A).f 1).hom c.val =
    ((relativeCochainInclusion Q Y B).f 1 ≫ (Functor.singularPullback Q f).f 1).hom c.val at hIncl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hIncl
  change ChainDual.degreewiseChainDualEquiv (TopCat.toSSet.obj X) Q 1
      (((relativeCochainInclusion Q X A).f 1).hom (((relativeSingularCochainsMap Q f hf).f 1).hom c.val))
        (periodEdge (R := ℚ) p) =
    ChainDual.degreewiseChainDualEquiv (TopCat.toSSet.obj Y) Q 1
      (((relativeCochainInclusion Q Y B).f 1).hom c.val) (periodEdge (R := ℚ) (p ≫ f))
  rw [hIncl]
  have hPull := LinearMap.congr_fun (degreewiseChainDualEquiv_pullback Q (TopCat.toSSet.map f) 1
      (((relativeCochainInclusion Q Y B).f 1).hom c.val)) (periodEdge (R := ℚ) p)
  dsimp only [LinearMap.comp_apply] at hPull
  rw [← periodEdge_pushforward (K := ℚ) p f]
  exact hPull

/-- Normalizing one transverse crossing determines the scale of any
relative class on a contractible chart with two complementary sides. -/
theorem relativeWallClass_eq_smul_of_crossing_evaluation
    (X : TopCat) [ContractibleSpace X] (A : Set X) (t : TopCat.I ⟶ X)
    (hparts : ∀ x : A, ∃ p : TopCat.I ⟶ TopCat.of A,
      p 0 = x ∧ ((p 1).val = t 0 ∨ (p 1).val = t 1))
    (a b : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1)
    (hunit : relativeDegreewiseChainDualEquiv Q X A 1 b.val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) = 1) :
    Representatives.cochainClass _ 1 a =
      (relativeDegreewiseChainDualEquiv Q X A 1 a.val
        ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t))) •
      Representatives.cochainClass _ 1 b := by
  let z := (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)
  let r := relativeDegreewiseChainDualEquiv Q X A 1 a.val z
  have hEval : relativeDegreewiseChainDualEquiv Q X A 1 a.val z =
      relativeDegreewiseChainDualEquiv Q X A 1 (r • b).val z := by
    change r = relativeDegreewiseChainDualEquiv Q X A 1 (r • b.val) z
    rw [map_smul, LinearMap.smul_apply, hunit]
    simp
  calc
    Representatives.cochainClass _ 1 a = Representatives.cochainClass _ 1 (r • b) :=
      relativeWallClass_eq_of_crossing_evaluation X A t hparts a (r • b) hEval
    _ = r • Representatives.cochainClass _ 1 b := map_smul _ _ _

#print axioms exists_relativePathCocycle
#print axioms relativePathCocycle_exists_potential
#print axioms relativePathCocycle_weighted_path_evaluation
#print axioms relativeWallClass_eq_of_crossing_evaluation
#print axioms relativePathCocycle_pullback_evaluation
#print axioms relativeWallClass_eq_smul_of_crossing_evaluation

end

end MumfordUpstream
