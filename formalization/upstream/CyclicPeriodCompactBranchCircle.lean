import MumfordUpstream.CyclicPeriodCompactBranchDisk
import MumfordUpstream.CyclicPeriodSingularWordNaturality
import OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel
import Mathlib.Analysis.Convex.Contractible

/-! # The finite ramification circles vanish in compact singular homology -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Mumford.Cubic Mumford.CyclicPeriodField Set
open OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped Simplicial

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Postcompose the representative path of a based loop with a continuous map. -/
def compactPeriodLoopMap {X Y : TopCat} {x : X} (γ : X.Path x x) (f : X ⟶ Y) : Y.Path (f x) (f x) where
  hom := γ.hom ≫ f
  hom₀ := by
    change f (γ.hom 0) = f x
    rw [γ.hom₀]
  hom₁ := by
    change f (γ.hom 1) = f x
    rw [γ.hom₁]

private def loopCycle (R : Type) [CommRing R] {X : TopCat}
    {x : X} (γ : X.Path x x) : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := R) X) 1 := by
  let K := TopCat.toSSet.obj X
  let σ := TopCat.toSSetObj₁Equiv.symm γ.hom
  refine ⟨ChainDual.simplexChain K σ, (ChainRepresentatives.mem_chainCycles_iff_succ _ 0 _).mpr ?_⟩
  change (Evaluation.singularScalarChains (R := R) X).d 1 0 (ChainDual.simplexChain K σ) = 0
  rw [ChainDual.simplexChain_boundary (n := 0), Fin.sum_univ_two]
  simp [σ, γ.hom₀, γ.hom₁]

/-- The ordinary singular homology class of the literal one-simplex of a loop. -/
def compactPeriodLoopClass (R : Type) [CommRing R] {X : TopCat}
    {x : X} (γ : X.Path x x) : (Evaluation.singularScalarChains (R := R) X).homology 1 :=
  ChainRepresentatives.chainClass _ 1 (loopCycle R γ)

private theorem loopClass_mapLoop (R : Type) [CommRing R] {X Y : TopCat}
    {x : X} (γ : X.Path x x) (f : X ⟶ Y) :
    singularHomologyPushforward (R := R) f 1 (compactPeriodLoopClass R γ) =
      compactPeriodLoopClass R (compactPeriodLoopMap γ f) := by
  unfold compactPeriodLoopClass
  rw [singularHomologyPushforward_class]
  apply congrArg (ChainRepresentatives.chainClass (Evaluation.singularScalarChains Y) 1)
  apply Subtype.ext
  change (simplicialScalarChainMap (R := R) (TopCat.toSSet.map f)).f 1
      (ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm γ.hom)) =
    ChainDual.simplexChain (TopCat.toSSet.obj Y) (TopCat.toSSetObj₁Equiv.symm (γ.hom ≫ f))
  rw [simplicialScalarChainMap_simplex, oneSimplex_comp]

/-- The specified finite-branch circle bounds in the actual compact curve. -/
theorem compactFiniteBranchCircle_class_zero (R : Type) [CommRing R]
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (chart : C(finitePuncturedDisk r, unbranchedCover b p))
    (ht : ∀ s, (chart s).val.1 = branchParameter b p i s.val) :
    compactPeriodLoopClass R (compactPeriodLoopMap (finiteBranchCirclePath r hr)
      (TopCat.ofHom chart ≫ compactPeriodPathInclusion b p hp)) = 0 := by
  obtain ⟨g, hg, _⟩ := exists_finiteBranchDiskExtension b p hp i hr chart ht
  let V := (Metric.ball (0 : ℂ) r : Set ℂ)
  let a : TopCat.of (finitePuncturedDisk r) ⟶ TopCat.of V :=
    TopCat.ofHom ⟨fun s => ⟨s.val, s.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let f := TopCat.ofHom g
  have h : a ≫ f = TopCat.ofHom chart ≫ compactPeriodPathInclusion b p hp := by
    apply TopCat.ext
    exact hg
  rw [← h]
  let γ := finiteBranchCirclePath r hr
  have hγ : compactPeriodLoopClass R (compactPeriodLoopMap γ (a ≫ f)) =
      compactPeriodLoopClass R (compactPeriodLoopMap (compactPeriodLoopMap γ a) f) := by
    unfold compactPeriodLoopClass
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change ChainDual.simplexChain _ (TopCat.toSSetObj₁Equiv.symm (γ.hom ≫ a ≫ f)) =
      ChainDual.simplexChain _ (TopCat.toSSetObj₁Equiv.symm ((γ.hom ≫ a) ≫ f))
    rw [Category.assoc]
  rw [hγ, ← loopClass_mapLoop]
  let : ContractibleSpace (TopCat.of V) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr⟩
  have hV : IsZero ((Evaluation.singularScalarChains (R := R) (TopCat.of V)).homology 1) :=
    Cycles.isZero_singularHomology_of_contractible (ModuleCat.of R R) (TopCat.of V) 1 (by decide)
  let := ModuleCat.subsingleton_of_isZero hV
  rw [Subsingleton.elim (compactPeriodLoopClass R (compactPeriodLoopMap γ a)) 0]
  exact (singularHomologyPushforward (R := R) f 1).hom.map_zero

#print axioms compactFiniteBranchCircle_class_zero

end

end MumfordUpstream.CyclicPeriodCompactCurve
