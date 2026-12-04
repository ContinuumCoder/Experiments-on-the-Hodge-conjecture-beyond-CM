import MumfordUpstream.CyclicPeriodSingularWords
import MumfordUpstream.CyclicPeriodAnalyticBettiRestriction
import OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

/-! The integral homology marking of each closed period word is natural
under its actual continuous image in the moving and compact covers. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Opposite Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {b : CoverType} {p : IncidenceIndex → ℂ} {R : Type} [CommRing R] {X Y : TopCat}

/-- The standard singular one-simplex associated to a path is natural
under postcomposition by a genuine continuous map. -/
theorem oneSimplex_comp (a : TopCat.I ⟶ X) (f : X ⟶ Y) :
    (TopCat.toSSet.map f).app (op ⦋1⦌) (TopCat.toSSetObj₁Equiv.symm a) =
      TopCat.toSSetObj₁Equiv.symm (a ≫ f) := by
  apply TopCat.toSSetObj₁Equiv.injective
  rw [Equiv.apply_symm_apply]
  apply TopCat.ext
  intro t
  have h (s : TopCat.toSSet.obj X _⦋1⦌) :
      TopCat.toSSetObj₁Equiv ((TopCat.toSSet.map f).app (op ⦋1⦌) s) t =
        f (TopCat.toSSetObj₁Equiv s t) := rfl
  rw [h,Equiv.apply_symm_apply]
  rfl

theorem CoverPeriodWord.singularChain_pushforward {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) (j : TopCat.of (unbranchedCover b p) ⟶ X) (f : X ⟶ Y) :
    (singularScalarChainMap (R := R) f).f 1 (W.singularChain (R := R) j) =
      W.singularChain (R := R) (j ≫ f) := by
  induction W with
  | nil =>
    simpa only [CoverPeriodWord.singularChain] using ((singularScalarChainMap (R := R) f).f 1).hom.map_zero
  | segment P =>
    change (simplicialScalarChainMap (R := R) (TopCat.toSSet.map f)).f 1
      (ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm (P.toTopPath ≫ j))) =
      ChainDual.simplexChain (TopCat.toSSet.obj Y) (TopCat.toSSetObj₁Equiv.symm (P.toTopPath ≫ j ≫ f))
    rw [simplicialScalarChainMap_simplex,oneSimplex_comp,Category.assoc]
  | append P Q hP hQ => simp only [CoverPeriodWord.singularChain,map_add,hP,hQ]
  | reverse P hP => simp only [CoverPeriodWord.singularChain,map_neg,hP]

/-- Genuine singular pushforward transports the exact finite period word
to the class of the images of its intervals. -/
theorem ClosedPeriodWord.singularClass_pushforward (W : ClosedPeriodWord b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) (f : X ⟶ Y) :
    singularHomologyPushforward (R := R) f 1 (W.singularClass (R := R) j) =
      W.singularClass (R := R) (j ≫ f) := by
  change singularHomologyPushforward (R := R) f 1
      (ChainRepresentatives.chainClass (Evaluation.singularScalarChains X) 1 (W.singularCycle (R := R) j)) = _
  rw [singularHomologyPushforward_class]
  change ChainRepresentatives.chainClass (Evaluation.singularScalarChains Y) 1
      (chainCycleMap (singularScalarChainMap (R := R) f) 1 (W.singularCycle (R := R) j)) =
    ChainRepresentatives.chainClass (Evaluation.singularScalarChains Y) 1 (W.singularCycle (R := R) (j ≫ f))
  apply congrArg (ChainRepresentatives.chainClass (Evaluation.singularScalarChains Y) 1)
  apply Subtype.ext
  exact W.2.singularChain_pushforward j f

theorem ClosedPeriodWord.singularEvaluation_pullback (W : ClosedPeriodWord b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) (f : X ⟶ Y) (M : ModuleCat R)
    (α : Basic.singularCohomology M Y 1) :
    Evaluation.singularEvaluation M X 1 (Functor.singularCohomologyPullback M f 1 α) (W.singularClass (R := R) j) =
      Evaluation.singularEvaluation M Y 1 α (W.singularClass (R := R) (j ≫ f)) := by
  rw [singularEvaluation_naturality,W.singularClass_pushforward]

open MumfordUpstream.CyclicPeriodCompactCurve

/-- Evaluation on the source path word equals evaluation on the literal
compact homology class of its inclusion. -/
theorem ClosedPeriodWord.compactBettiRestriction_evaluation (W : ClosedPeriodWord b p)
    (hp : Function.Injective p) (α : compactPeriodBettiH1 b p hp) :
    Evaluation.singularEvaluation (ModuleCat.of ℂ ℂ) (unbranchedPeriodSpace b p) 1
      (compactPeriodBettiH1RestrictAnalytic b p hp α) (W.singularClass (R := ℂ) (𝟙 _)) =
      Evaluation.singularEvaluation (ModuleCat.of ℂ ℂ) _ 1 α
        (W.singularClass (R := ℂ) (unbranchedPeriodInclusion b p hp)) := by
  simpa only [Category.id_comp,compactPeriodBettiH1RestrictAnalytic,unbranchedPeriodSpace] using
    W.singularEvaluation_pullback (𝟙 (unbranchedPeriodSpace b p))
    (unbranchedPeriodInclusion b p hp) (ModuleCat.of ℂ ℂ) α

#print axioms CoverPeriodWord.singularChain_pushforward
#print axioms ClosedPeriodWord.singularClass_pushforward
#print axioms ClosedPeriodWord.compactBettiRestriction_evaluation

end

end Mumford.CyclicPeriodField
