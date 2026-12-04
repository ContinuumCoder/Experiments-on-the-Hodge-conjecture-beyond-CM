import Mumford.CyclicPeriodClosedWordTransport
import Mumford.CyclicPeriodGeometricTransport
import Mumford.CyclicPeriodPathReversal

/-! The transported period ratios use closed chains of actual intervals
in each moved cover, with no fictitious sign or endpoint operations. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {b : CoverType} {p q : IncidenceIndex → ℂ} {K : Set ℂ}

private theorem endpoint_mem_of_baseSupport {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) (hW : W.baseSupport ⊆ K) : x.val.1 ∈ K ↔ y.val.1 ∈ K := by
  induction W with
  | nil => rfl
  | segment P =>
    have hp : MapsTo P.base (uIcc (0:ℝ) 1) K := fun _ ht => hW ⟨_,ht,rfl⟩
    exact iff_of_true (P.start_mem_of_mapsTo hp) (P.finish_mem_of_mapsTo hp)
  | append P Q hP hQ => exact (hP (subset_union_left.trans hW)).trans (hQ (subset_union_right.trans hW))
  | reverse P hP => exact (hP hW).symm

/-- The numerical transported integral of a word is the integral of an
actual path chain in the new cover with the transported endpoints. -/
theorem CoverPeriodWord.transportedPeriod_geometricChain {E : Type} {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) (hW : W.baseSupport ⊆ K) (hx : x.val.1 ∈ K) (hy : y.val.1 ∈ K)
    (u : E → ℂ → ℂ) (e : E) (hu : ContinuousOn (u e) K)
    (hU : ∀ t ∈ K, u e t ≠ 0 ∧ (u e t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) :
    GeometricCoverPeriodChain (fun _ => 1)
      (transportUnbranchedPoint x hx hU) (transportUnbranchedPoint y hy hU) (W.transportedPeriod u e) := by
  induction W with
  | nil x => exact .refl _
  | segment P =>
    have hp : MapsTo P.base (uIcc (0:ℝ) 1) K := fun _ ht => hW ⟨_,ht,rfl⟩
    have hPath := GeometricCoverPeriodChain.path (q := fun _ => 1) (P.transportByRoot hp hu hU)
    rw [CoverIntervalPath.transportByRoot_integral_one] at hPath
    exact hPath
  | append P Q hP hQ =>
    have hLP := subset_union_left.trans hW
    have hRQ := subset_union_right.trans hW
    have hz := (endpoint_mem_of_baseSupport P hLP).mp hx
    exact (hP hLP hx hz).trans (hQ hRQ hz hy)
  | reverse P hP => exact (hP hW hy hx).reverse

/-- On the unbranched moved cover the transported period is represented
by a closed chain of actual intervals through one transported basepoint. -/
theorem ClosedPeriodWord.transportedPeriod_is_genuine {E : Type}
    (W : ClosedPeriodWord b p) (hW : W.2.baseSupport ⊆ K) (hBase : W.1.val.1 ∈ K)
    (u : E → ℂ → ℂ) (e : E) (hu : ContinuousOn (u e) K)
    (hU : ∀ t ∈ K, u e t ≠ 0 ∧ (u e t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) :
    GeometricCoverPeriodChain (fun _ => 1)
      (transportUnbranchedPoint W.1 hBase hU) (transportUnbranchedPoint W.1 hBase hU)
      (W.2.transportedPeriod u e) :=
  W.2.transportedPeriod_geometricChain hW hBase hBase u e hu hU

#print axioms ClosedPeriodWord.transportedPeriod_is_genuine

end

end Mumford.CyclicPeriodField
