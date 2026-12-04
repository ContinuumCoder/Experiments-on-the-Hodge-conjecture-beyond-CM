import MumfordUpstream.PeriodIntervalCharacterChain
import MumfordUpstream.CyclicPeriodSingularWordNaturality

/-! A closed regularized interval may be computed in a subspace that
contains its lifted path and is invariant under the deck map. -/

namespace MumfordUpstream

open CategoryTheory Finset Function
open Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat}

theorem periodEdge_pushforward (a : TopCat.I ⟶ X) (f : X ⟶ Y) :
    (singularScalarChainMap (R := K) f).f 1 (periodEdge (R := K) a) =
      periodEdge (R := K) (a ≫ f) := by
  change (simplicialScalarChainMap (R := K) (TopCat.toSSet.map f)).f 1
    (ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm a)) =
    ChainDual.simplexChain (TopCat.toSSet.obj Y) (TopCat.toSSetObj₁Equiv.symm (a ≫ f))
  rw [simplicialScalarChainMap_simplex,oneSimplex_comp]

theorem periodEdgeIterate_comp (a : TopCat.I ⟶ X) (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hf : d ≫ f = f ≫ e) (k : ℕ) :
    periodEdgeIterate a d k ≫ f = periodEdgeIterate (a ≫ f) e k := by
  apply TopCat.ext
  intro s
  have h (x : X) : f (d x) = e (f x) := ConcreteCategory.congr_hom hf x
  change f ((d.hom^[k]) (a s)) = (e.hom^[k]) (f (a s))
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (h _).trans (congrArg e.hom ih)

theorem primitiveIntervalCharacterCycle_pushforward
    (a : TopCat.I ⟶ X) (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hf : d ≫ f = f ≫ e) (z : K) (n : ℕ) (hz : z^2 ≠ 1) (hOrder : z^(2*n) = 1)
    (h₀ : d (d (a 0)) = a 0) (h₁ : d (d (a 1)) = a 1)
    (he₀ : e (e ((a ≫ f) 0)) = (a ≫ f) 0) (he₁ : e (e ((a ≫ f) 1)) = (a ≫ f) 1) :
    singularHomologyPushforward (R := K) f 1
      (ChainRepresentatives.chainClass _ 1 (primitiveIntervalCharacterCycle a d z n hz hOrder h₀ h₁)) =
    ChainRepresentatives.chainClass _ 1 (primitiveIntervalCharacterCycle (a ≫ f) e z n hz hOrder he₀ he₁) := by
  rw [singularHomologyPushforward_class]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  change (singularScalarChainMap (R := K) f).f 1 (((2*n : ℕ) : K)⁻¹ •
    ∑ k ∈ range (2*n), z^k • periodEdge (R := K) (periodEdgeIterate a d k)) = _
  rw [map_smul,map_sum]
  simp_rw [map_smul,periodEdge_pushforward,periodEdgeIterate_comp a d e f hf]
  rfl

theorem periodEdgeDifference_pushforward
    (a : TopCat.I ⟶ X) (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hf : d ≫ f = f ≫ e)
    (h₀ : d (a 0) = a 0) (h₁ : d (a 1) = a 1)
    (he₀ : e ((a ≫ f) 0) = (a ≫ f) 0) (he₁ : e ((a ≫ f) 1) = (a ≫ f) 1) :
    singularHomologyPushforward (R := K) f 1
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) a d h₀ h₁)) =
    ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) (a ≫ f) e he₀ he₁) := by
  rw [singularHomologyPushforward_class]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  change (singularScalarChainMap (R := K) f).f 1
      (periodEdge (R := K) (a ≫ d) - periodEdge (R := K) a) =
    periodEdge (R := K) ((a ≫ f) ≫ e) - periodEdge (R := K) (a ≫ f)
  rw [map_sub,periodEdge_pushforward,periodEdge_pushforward,Category.assoc a d f,hf,
    Category.assoc a f e]

#print axioms primitiveIntervalCharacterCycle_pushforward
#print axioms periodEdgeDifference_pushforward

end

end MumfordUpstream
