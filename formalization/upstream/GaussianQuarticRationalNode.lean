import MumfordUpstream.GaussianQuarticConicSpecialization
import MumfordUpstream.GaussianQuarticPlaneConicGeometry

/-! The plane parameter becomes rational once the branch node is marked. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford.Cubic Mumford.DoubleSolid
open Set
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

private theorem scaledDiscriminant_map {R K : Type} [CommRing R] [CommRing K]
    (f : R →+* K) (q : R[X]) (a : K) :
    quadraticCoefficientDiscriminant (Polynomial.C a * q.map f) =
      a^2 * f (quadraticCoefficientDiscriminant q) := by
  simp only [quadraticCoefficientDiscriminant, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    map_sub, Polynomial.coeff_map, map_mul, map_pow, map_ofNat]
  ring

def gaussianQuarticNodeParameter (p : IncidenceIndex → ℂ) (c s y : ℂ) : ℂ :=
  (gaussianQuarticNodeParameterNumerator p c s).eval y /
    (gaussianQuarticNodeParameterDenominator p s).eval y

theorem gaussianQuarticPlaneResidual_at_nodeParameter
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s y : ℂ)
    (hy : (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0) :
    MvPolynomial.eval ![l p+r p+y,0]
      (gaussianQuarticPlaneResidual p c s (gaussianQuarticNodeParameter p c s y)) = 0 := by
  rw [← monicBranchLineCoordinates_eval, gaussianQuarticPlaneResidual_on_branchLine p hp]
  exact gaussianQuarticNodeParameter_residual_zero p c s y hy

theorem gaussianQuarticConic_cofinite_rationalNode
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ} (hc : c ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad, t ≠ 0 ∧ ∃ y : ℂ,
      (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0 ∧
      gaussianQuarticNodeParameter p c s y = t ∧
      quadraticCoefficientDiscriminant (gaussianQuarticConicPolynomial p c s t y) ≠ 0 := by
  obtain ⟨bad,hbad,h⟩ := gaussianQuarticConic_cofinite_nonzeroDiscriminant p hp hc hs hs₁
  refine ⟨bad.insert 0,hbad.insert 0,fun t ht => ?_⟩
  have ht₀ : t ≠ 0 := fun he => ht (Set.mem_insert_iff.mpr (Or.inl he))
  have htB : t ∉ bad := fun hm => ht (Set.mem_insert_of_mem 0 hm)
  obtain ⟨y,hy,hΔ⟩ := h t htB
  have hy' : (gaussianQuarticBranchLineResidual p c s t).eval y = 0 := by
    rw [← gaussianQuarticPlaneResidual_on_branchLine p hp,monicBranchLineCoordinates_eval]
    exact hy
  obtain ⟨hD,hT⟩ := gaussianQuarticNodeParameter_of_residual_zero p hp hc hs hs₁ hy'
  exact ⟨ht₀,y,hD,hT,hΔ⟩

theorem exists_gaussianQuarticRationalNodeConic
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ} (hc : c ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ y u : ℂ, (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0 ∧
      let t := gaussianQuarticNodeParameter p c s y
      t ≠ 0 ∧ quadraticCoefficientDiscriminant (gaussianQuarticSlopeRadicand p c s t y u) ≠ 0 ∧
        (gaussianQuarticSlopeDenominator p s t y u).eval 1 ≠ 0 := by
  obtain ⟨bad,hbad,h⟩ := gaussianQuarticConic_cofinite_rationalNode p hp hc hs hs₁
  obtain ⟨t,ht⟩ := hbad.exists_notMem
  obtain ⟨ht₀,y,hD,hT,hΔ⟩ := h t ht
  obtain ⟨bad',hbad',hU⟩ := gaussianQuarticSlopeDenominator_cofinite_nonzero p hp hs hs₁ ht₀ y
  let Q := gaussianQuarticConicPolynomial p c s t y
  let D := quadraticCoefficientDiscriminant Q
  obtain ⟨u,hu⟩ := (hbad'.union (Polynomial.rootSet_finite (p := D) ℂ)).exists_notMem
  have hD' : D.eval u ≠ 0 := fun hz => hu (Or.inr (Polynomial.mem_rootSet.mpr ⟨hΔ,hz⟩))
  have hΔ' : quadraticCoefficientDiscriminant (gaussianQuarticSlopeRadicand p c s t y u) ≠ 0 := by
    change quadraticCoefficientDiscriminant
      (Polynomial.C (c*s*(s-1)) * Q.map (Polynomial.evalRingHom u)) ≠ 0
    rw [scaledDiscriminant_map]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc hs) (sub_ne_zero.mpr hs₁))) hD'
  refine ⟨y,u,hD,?_⟩
  dsimp only
  rw [hT]
  exact ⟨ht₀,hΔ',hU u (fun hm => hu (Or.inl hm))⟩

#print axioms gaussianQuarticConic_cofinite_rationalNode
#print axioms exists_gaussianQuarticRationalNodeConic

end
end MumfordUpstream.GaussianWeierstrassScheme
