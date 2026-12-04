import MumfordUpstream.CyclicPeriodSingularWordNaturality
import Mumford.CyclicPeriodDiskReplacement
import OAI.AlgebraicTopology.Cohomology.Singular.CubicalTriangulationComparison

/-! Replacing an interval inside a single covering chart also preserves
its contribution to the genuine compact homology class. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory CategoryTheory.Limits Opposite Set Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {b : CoverType} {p : IncidenceIndex → ℂ}

private def diskSpace (D : UnbranchedAnalyticDisk b p) := TopCat.of ↥(Metric.ball D.center D.radius)

private def diskGraph (D : UnbranchedAnalyticDisk b p) : diskSpace D ⟶ TopCat.of (unbranchedCover b p) := by
  let B := Metric.ball D.center D.radius
  have h : ContinuousOn D.root B :=
    fun x hx => (D.root_analytic x hx).continuousAt.continuousWithinAt
  have hc : Continuous (fun x : B => D.root x.val) := continuousOn_iff_continuous_domRestrict.mp h
  exact TopCat.ofHom ⟨fun x => D.point x.val x.property, (continuous_subtype_val.prodMk hc).subtype_mk _⟩

private theorem in_interval (t : TopCat.I) : t.down.val ∈ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  exact t.down.property

private def diskPath (D : UnbranchedAnalyticDisk b p) (P : CoverIntervalPath b p)
    (hBase : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius)) : TopCat.I ⟶ diskSpace D :=
  TopCat.ofHom ⟨fun t => ⟨(P.toTopPath t).val.1,hBase (in_interval t)⟩,
    (continuous_subtype_val.fst.comp P.toTopPath.hom.continuous).subtype_mk _⟩

private theorem diskPath_comp_graph (D : UnbranchedAnalyticDisk b p) (P : CoverIntervalPath b p)
    (hBase : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hStart : P.lift 0 = D.root (P.base 0)) : diskPath D P hBase ≫ diskGraph D = P.toTopPath := by
  apply TopCat.ext
  intro t
  apply Subtype.ext
  change (P.base t.down.val,D.root (P.base t.down.val)) = (P.base t.down.val,P.lift t.down.val)
  exact Prod.ext rfl ((coverInterval_lift_eq_diskRoot D P hBase hStart) (in_interval t)).symm

/-- Traverse `P` and return along `Q`, using the equal endpoints for the
two incidences in the typed closed word. -/
def ClosedPeriodWord.twoIntervals (P Q : CoverIntervalPath b p) (hs : P.start = Q.start)
    (hf : P.finish = Q.finish) : ClosedPeriodWord b p :=
  let Q' : CoverIntervalPath b p := { Q with
    start := P.start
    finish := P.finish
    start_eq := Q.start_eq.trans (congrArg Subtype.val hs.symm)
    finish_eq := Q.finish_eq.trans (congrArg Subtype.val hf.symm) }
  ⟨P.start,.append (.segment P) (.reverse (.segment Q'))⟩

variable {R : Type} [CommRing R]

private theorem native_edge_boundary {X : TopCat} (P : TopCat.I ⟶ X) :
    (Evaluation.singularScalarChains (R := R) X).d 1 0
      (ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm P)) =
      ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm (P 1)) -
        ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm (P 0)) := by
  rw [ChainDual.simplexChain_boundary (n := 0),Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The difference between two lifted intervals on the same initial
sheet of an analytic disk is zero in native singular homology. This
applies after inclusion into the actual compact curve. -/
theorem ClosedPeriodWord.twoIntervals_disk_singularClass_zero {X : TopCat}
    (D : UnbranchedAnalyticDisk b p) (P Q : CoverIntervalPath b p)
    (hs : P.start = Q.start) (hf : P.finish = Q.finish)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hQ : MapsTo Q.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hStart : P.lift 0 = D.root (P.base 0)) (j : TopCat.of (unbranchedCover b p) ⟶ X) :
    (ClosedPeriodWord.twoIntervals P Q hs hf).singularClass (R := R) j = 0 := by
  let B := diskSpace D
  let K := TopCat.toSSet.obj B
  let L := Evaluation.singularScalarChains (R := R) B
  let dP := diskPath D P hP
  let dQ := diskPath D Q hQ
  let eP := TopCat.toSSetObj₁Equiv.symm dP
  let eQ := TopCat.toSSetObj₁Equiv.symm dQ
  let zVal : L.X 1 := ChainDual.simplexChain K eP - ChainDual.simplexChain K eQ
  have hS : (P.base 0,P.lift 0) = (Q.base 0,Q.lift 0) :=
    P.start_eq.trans ((congrArg Subtype.val hs).trans Q.start_eq.symm)
  have hF : (P.base 1,P.lift 1) = (Q.base 1,Q.lift 1) :=
    P.finish_eq.trans ((congrArg Subtype.val hf).trans Q.finish_eq.symm)
  have hD0 : dP 0 = dQ 0 := Subtype.ext (congrArg Prod.fst hS)
  have hD1 : dP 1 = dQ 1 := Subtype.ext (congrArg Prod.fst hF)
  let z : ChainRepresentatives.chainCycles L 1 := ⟨zVal,
    (ChainRepresentatives.mem_chainCycles_iff_succ L 0 _).mpr (by
      change L.d 1 0 (ChainDual.simplexChain K eP - ChainDual.simplexChain K eQ) = 0
      rw [map_sub,native_edge_boundary dP,native_edge_boundary dQ,hD0,hD1,sub_self])⟩
  have hNonempty : (Metric.ball D.center D.radius).Nonempty :=
    ⟨D.center,Metric.mem_ball_self D.radius_pos⟩
  have : ContractibleSpace B := (convex_ball D.center D.radius).contractibleSpace hNonempty
  have hz : ChainRepresentatives.chainClass L 1 z = 0 := by
    have hZero := CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible
      (ModuleCat.of R R) B 1 (by decide)
    have hSub : Subsingleton (L.homology 1) := ModuleCat.isZero_iff_subsingleton.mp hZero
    exact Subsingleton.elim _ _
  let f := diskGraph D ≫ j
  have hPGraph := diskPath_comp_graph D P hP hStart
  have hStartQ : Q.lift 0 = D.root (Q.base 0) := by
    have hb : P.base 0 = Q.base 0 := congrArg Prod.fst hS
    have hl : P.lift 0 = Q.lift 0 := congrArg Prod.snd hS
    rw [← hb,← hl,hStart]
  have hQGraph := diskPath_comp_graph D Q hQ hStartQ
  have hEq : chainCycleMap (singularScalarChainMap (R := R) f) 1 z =
      (ClosedPeriodWord.twoIntervals P Q hs hf).singularCycle (R := R) j := by
    apply Subtype.ext
    let K' := TopCat.toSSet.obj X
    change (simplicialScalarChainMap (R := R) (TopCat.toSSet.map f)).f 1
      (ChainDual.simplexChain K eP - ChainDual.simplexChain K eQ) =
      ChainDual.simplexChain K' (TopCat.toSSetObj₁Equiv.symm (P.toTopPath ≫ j)) +
        -ChainDual.simplexChain K' (TopCat.toSSetObj₁Equiv.symm (Q.toTopPath ≫ j))
    rw [map_sub,simplicialScalarChainMap_simplex,simplicialScalarChainMap_simplex,
      oneSimplex_comp dP f,oneSimplex_comp dQ f]
    have heP : dP ≫ f = P.toTopPath ≫ j := by
      change dP ≫ (diskGraph D ≫ j) = _
      rw [← Category.assoc,hPGraph]
    have heQ : dQ ≫ f = Q.toTopPath ≫ j := by
      change dQ ≫ (diskGraph D ≫ j) = _
      rw [← Category.assoc,hQGraph]
    rw [heP,heQ,sub_eq_add_neg]
  have hPush := singularHomologyPushforward_class (R := R) f 1 z
  rw [hz,map_zero,hEq] at hPush
  exact hPush.symm

#print axioms ClosedPeriodWord.twoIntervals_disk_singularClass_zero

end

end Mumford.CyclicPeriodField
