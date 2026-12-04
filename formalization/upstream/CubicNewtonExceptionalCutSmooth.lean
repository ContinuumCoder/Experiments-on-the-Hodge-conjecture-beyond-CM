import MumfordUpstream.CubicNewtonCoordinateCutDimension
import MumfordUpstream.SmoothFromClosedPointCharts
import Mumford.CubicToricReducedBoundary

/-! Every chartwise closed intersection containing an exceptional
coordinate is a smooth scheme of the expected dimension bound. -/

namespace MumfordUpstream.CubicNewtonCoordinateCuts

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem exceptionalAxis_weight_nonzero (a : Fin 29) (i : Fin 5) (j : NewtonVariable)
    (hi : i ∈ chartExceptionalAxes a) : naturalWeight ((chart a).point i) j ≠ 0 := by
  revert a i j
  decide

theorem monomialMap_eq_zero_of_exceptionalAxis (a : Fin 29) (i : Fin 5)
    (hi : i ∈ chartExceptionalAxes a) (y : Fin 5 → ℂ) (hy : y i = 0) : monomialMap a y = 0 := by
  funext j
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hy, zero_pow (exceptionalAxis_weight_nonzero a i j hi)]

/-- All points over a selected exceptional axis have the origin
as their Newton projection, so the pointwise smoothness test is global. -/
theorem smooth_exceptionalCoordinateCut
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (a : Fin 29) (S : Finset (Fin 5)) (i : Fin 5) (hi : i ∈ S) (he : i ∈ chartExceptionalAxes a) :
    Smooth (cutStructure S (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))) := by
  let p := strictPolynomial a (normalizedLocalPolynomial κ δ f + G)
  apply smooth_of_closedPoint_smoothLocus (cutStructure S p)
  intro v hv
  obtain ⟨χ,hχ⟩ := Spec.map_surjective v
  let m := CommRingCat.ofHom (algebraMap ℂ (cutRing S p))
  have hc : m ≫ χ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hχ]
    exact hv
  let ψ : cutRing S p →ₐ[ℂ] ℂ :=
    ⟨χ.hom, fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) r⟩
  have hp : Ideal.Quotient.mk (cutIdeal S p) (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i,hi,rfl⟩))
  have h0 := monomialMap_eq_zero_of_exceptionalAxis a i he
    (fun j => ψ (Ideal.Quotient.mk (cutIdeal S p) (X j))) (by rw [hp,map_zero])
  rw [← hχ]
  exact cut_mem_smoothLocus_over_origin κ δ f hκ ht G hG a S ψ h0

theorem exceptionalCoordinateCut_krullDim_add_one_le
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (a : Fin 29) (S : Finset (Fin 5)) (i : Fin 5) (he : i ∈ chartExceptionalAxes a) :
    ringKrullDim (cutRing S (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))) + 1 ≤
      ((5 - S.card : ℕ) : WithBot ℕ∞) := by
  let y : Fin 5 → ℂ := 0
  have hS : ∀ j ∈ S, y j = 0 := fun _ _ => rfl
  have h0 := monomialMap_eq_zero_of_exceptionalAxis a i he y (by rfl)
  apply cutRing_krullDim_add_one_le S
  intro h
  have hP : eval y (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) = 0 := by
    rw [← coordinateCut_eval S y hS, h, map_zero]
  obtain ⟨_,j,hj⟩ := coordinateCut_transverse_over_origin κ δ f hκ ht G hG a S y hS h0 hP
  exact hj (by simp only [h,map_zero])

#print axioms smooth_exceptionalCoordinateCut
#print axioms exceptionalCoordinateCut_krullDim_add_one_le

end
end MumfordUpstream.CubicNewtonCoordinateCuts
