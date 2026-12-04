import MumfordUpstream.CyclicPeriodSingularWordNaturality
import Mumford.CyclicPeriodClosedWordTransport
import Mumford.CyclicPeriodGeometricTransport
import Mumford.CyclicPeriodCompatibleMarking

/-! The actual unbranched marking moves the same finite word of paths.
Its period and its class in the moved compact curve use that word. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Polynomial Set Filter Topology Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {b : CoverType} {p q : IncidenceIndex → ℂ} {K : Set ℂ}
variable (H : unbranchedCover b p ≃ₜ unbranchedCover b q) (u : ℂ → ℂ)
    (hu : ContinuousOn u K)
    (hRoot : ∀ t ∈ K, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t)
    (hH : ∀ z : unbranchedCover b p, z.val.1 ∈ K → (H z).val = (z.val.1,u z.val.1*z.val.2))

private def CoverIntervalPath.movedByMarking (P : CoverIntervalPath b p)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) K) : CoverIntervalPath b q := by
  let Q := P.transportByRoot hP hu hRoot
  have hS : Q.start = H P.start := by
    apply Subtype.ext
    exact (transportUnbranchedPoint_val P.start (P.start_mem_of_mapsTo hP) hRoot).trans
      (hH P.start (P.start_mem_of_mapsTo hP)).symm
  have hF : Q.finish = H P.finish := by
    apply Subtype.ext
    exact (transportUnbranchedPoint_val P.finish (P.finish_mem_of_mapsTo hP) hRoot).trans
      (hH P.finish (P.finish_mem_of_mapsTo hP)).symm
  exact { Q with
    start := H P.start
    finish := H P.finish
    start_eq := Q.start_eq.trans (congrArg Subtype.val hS)
    finish_eq := Q.finish_eq.trans (congrArg Subtype.val hF) }

private theorem CoverIntervalPath.movedByMarking_topPath (P : CoverIntervalPath b p)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) K) :
    (P.movedByMarking H u hu hRoot hH hP).toTopPath = P.toTopPath ≫ (TopCat.isoOfHomeo H).hom := by
  apply TopCat.ext
  intro t
  have ht : t.down.val ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact t.down.property
  apply Subtype.ext
  change (P.base t.down.val,u (P.base t.down.val)*P.lift t.down.val) = (H (P.toTopPath t)).val
  exact (hH (P.toTopPath t) (hP ht)).symm

/-- Move each actual path along the common marking, including its
endpoints and orientation. -/
def CoverPeriodWord.movedByMarking {x y : unbranchedCover b p} (W : CoverPeriodWord x y)
    (hW : W.baseSupport ⊆ K) : CoverPeriodWord (H x) (H y) := by
  induction W with
  | nil x => exact .nil (H x)
  | segment P =>
    exact .segment (P.movedByMarking H u hu hRoot hH (fun _ ht => hW ⟨_,ht,rfl⟩))
  | append P Q hP hQ => exact .append (hP (subset_union_left.trans hW)) (hQ (subset_union_right.trans hW))
  | reverse P hP => exact .reverse (hP hW)

def ClosedPeriodWord.movedByMarking (W : ClosedPeriodWord b p) (hW : W.2.baseSupport ⊆ K) :
    ClosedPeriodWord b q := ⟨H W.1,W.2.movedByMarking H u hu hRoot hH hW⟩

private theorem CoverPeriodWord.movedByMarking_singularChain {R : Type} [CommRing R] {X : TopCat}
    {x y : unbranchedCover b p} (W : CoverPeriodWord x y) (hW : W.baseSupport ⊆ K)
    (j : TopCat.of (unbranchedCover b q) ⟶ X) :
    (W.movedByMarking H u hu hRoot hH hW).singularChain (R := R) j =
      W.singularChain (R := R) ((TopCat.isoOfHomeo H).hom ≫ j) := by
  induction W with
  | nil => rfl
  | segment P =>
    have hP : MapsTo P.base (uIcc (0:ℝ) 1) K := fun _ ht => hW ⟨_,ht,rfl⟩
    change ChainDual.simplexChain (R := R) (TopCat.toSSet.obj X)
        (TopCat.toSSetObj₁Equiv.symm ((P.movedByMarking H u hu hRoot hH hP).toTopPath ≫ j)) =
      ChainDual.simplexChain (TopCat.toSSet.obj X)
        (TopCat.toSSetObj₁Equiv.symm (P.toTopPath ≫ (TopCat.isoOfHomeo H).hom ≫ j))
    rw [P.movedByMarking_topPath H u hu hRoot hH hP,Category.assoc]
  | append P Q hP hQ =>
    exact congrArg₂ (· + ·) (hP (subset_union_left.trans hW)) (hQ (subset_union_right.trans hW))
  | reverse P hP => exact congrArg Neg.neg (hP hW)

/-- The native homology class of the moved word is the pushforward of
the original loop class. The final map may be the genuine compact inclusion. -/
theorem ClosedPeriodWord.movedByMarking_singularClass {R : Type} [CommRing R] {X : TopCat}
    (W : ClosedPeriodWord b p) (hW : W.2.baseSupport ⊆ K) (j : TopCat.of (unbranchedCover b q) ⟶ X) :
    (W.movedByMarking H u hu hRoot hH hW).singularClass (R := R) j =
      singularHomologyPushforward (R := R) ((TopCat.isoOfHomeo H).hom ≫ j) 1 (W.singularClass (R := R) (𝟙 _)) := by
  rw [W.singularClass_pushforward,Category.id_comp]
  apply congrArg (ChainRepresentatives.chainClass (Evaluation.singularScalarChains X) 1)
  apply Subtype.ext
  exact W.2.movedByMarking_singularChain H u hu hRoot hH hW j

/-- Literal rational homology marking of the moved word in the proper
normalized cyclic curve. -/
theorem ClosedPeriodWord.movedByMarking_rationalCompactClass (W : ClosedPeriodWord b p)
    (hW : W.2.baseSupport ⊆ K) (hq : Function.Injective q) :
    (W.movedByMarking H u hu hRoot hH hW).singularClass (R := ℚ) (unbranchedPeriodInclusion b q hq) =
      singularHomologyPushforward (R := ℚ) ((TopCat.isoOfHomeo H).hom ≫ unbranchedPeriodInclusion b q hq) 1
        (W.singularClass (R := ℚ) (𝟙 _)) :=
  W.movedByMarking_singularClass H u hu hRoot hH hW (unbranchedPeriodInclusion b q hq)

private theorem CoverPeriodWord.movedByMarking_period {E : Type} {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) (hW : W.baseSupport ⊆ K) (U : E → ℂ → ℂ) (e : E)
    (hU : ∀ t ∈ K, u t = U e t) :
    (W.movedByMarking H u hu hRoot hH hW).periodLinearMap (0,-1) = W.transportedPeriod U e := by
  induction W with
  | nil => rfl
  | segment P =>
    let Q := P.movedByMarking H u hu hRoot hH (fun _ ht => hW ⟨_,ht,rfl⟩)
    change Q.periodLinearMap (0,-1) = P.wordSegmentPeriod U e
    apply intervalIntegral.integral_congr
    intro t ht
    have hC : periodCoefficient b q (Q.base t) (0,-1) = 1 := by
      rw [periodCoefficient_off_branches b q _ (Q.avoids_branches t ht)]
      simp [periodVelocityPolynomial]
    have hQt : Q.lift t = u (P.base t)*P.lift t := rfl
    have hBase : Q.base = P.base := rfl
    change deriv Q.base t * (periodCoefficient b q (Q.base t) (0,-1)/Q.lift t) =
      deriv P.base t * (U e (P.base t)*P.lift t)⁻¹
    rw [hC,hQt,hU _ (hW ⟨t,ht,rfl⟩),hBase,one_div]
  | append P Q hP hQ =>
    exact congrArg₂ (· + ·) (hP (subset_union_left.trans hW)) (hQ (subset_union_right.trans hW))
  | reverse P hP => exact congrArg Neg.neg (hP hW)

/-- The same moved word used in native homology has the actual integral
of `dt/y` from the period ratio construction. -/
theorem ClosedPeriodWord.movedByMarking_period {E : Type}
    (W : ClosedPeriodWord b p) (hW : W.2.baseSupport ⊆ K) (U : E → ℂ → ℂ) (e : E)
    (hU : ∀ t ∈ K, u t = U e t) :
    (W.movedByMarking H u hu hRoot hH hW).2.periodLinearMap (0,-1) = W.2.transportedPeriod U e :=
  W.2.movedByMarking_period H u hu hRoot hH hW U e hU

#print axioms ClosedPeriodWord.movedByMarking_singularClass
#print axioms ClosedPeriodWord.movedByMarking_rationalCompactClass
#print axioms ClosedPeriodWord.movedByMarking_period

/-- A moving compact path transport is realized by actual closed words
on the nearby covers. Their continued periods and their rational classes
in the proper curves come from one common marking of the source paths. -/
theorem eventually_closedWords_native_compact_marking {E ι : Type} [NormedAddCommGroup E]
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (P : E → IncidenceIndex → ℂ) (hP : ContinuousAt P 0) (hP₀ : P 0 = p)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ)
    (δ : ℝ) (hδ : 0 < δ) (U : E × ℂ → ℂ)
    (hU : ContinuousOn U (Metric.ball (0:E) δ ×ˢ K)) (hOne : ∀ t ∈ K, U (0,t) = 1)
    (hEq : ∀ e ∈ Metric.ball (0:E) δ, ∀ t ∈ K, U (e,t)^b.coverDegree *
      (coverBranchPolynomial b p).eval t = (coverBranchPolynomial b (P e)).eval t)
    (W : ι → ClosedPeriodWord b p) (hW : ∀ i, (W i).2.baseSupport ⊆ K) :
    ∀ᶠ e in 𝓝 (0:E), ∃ (hq : Function.Injective (P e)) (H : unbranchedCover b p ≃ₜ unbranchedCover b (P e))
      (V : ι → ClosedPeriodWord b (P e)), ∀ i,
      (V i).2.periodLinearMap (0,-1) = (W i).2.transportedPeriod (fun e t => U (e,t)) e ∧
      (V i).singularClass (R := ℚ) (unbranchedPeriodInclusion b (P e) hq) =
        singularHomologyPushforward (R := ℚ)
          ((TopCat.isoOfHomeo H).hom ≫ unbranchedPeriodInclusion b (P e) hq) 1
          ((W i).singularClass (R := ℚ) (𝟙 _)) := by
  obtain ⟨r,hr,h⟩ := eventually_branchCoverMarking_agrees_on_compact b p hp P hP hP₀ K hK hAvoid
    δ hδ U hU hOne hEq
  filter_upwards [h] with e he
  obtain ⟨Φ,v,hAgree,hCont,hPt,_,_,hV,⟨H,hH⟩,_⟩ := he
  have hq : Function.Injective (P e) := fun {i j} hij =>
    hp (Φ.injective ((hPt i).trans (hij.trans (hPt j).symm)))
  have hV' (t : ℂ) (ht : t ∈ K) : v t ≠ 0 ∧ v t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b (P e)).eval t := by
    simpa only [(hAgree t ht).1] using hV t
  have hH' (z : unbranchedCover b p) (hz : z.val.1 ∈ K) :
      (H z).val = (z.val.1,v z.val.1*z.val.2) := by
    rw [hH,(hAgree z.val.1 hz).1]
  let V (i : ι) := (W i).movedByMarking H v hCont.continuousOn hV' hH' (hW i)
  exact ⟨hq,H,V,fun i =>
    ⟨(W i).movedByMarking_period H v hCont.continuousOn hV' hH' (hW i) (fun e t => U (e,t)) e
      (fun t ht => (hAgree t ht).2),
      (W i).movedByMarking_rationalCompactClass H v hCont.continuousOn hV' hH' (hW i) hq⟩⟩

#print axioms eventually_closedWords_native_compact_marking

end

end Mumford.CyclicPeriodField
