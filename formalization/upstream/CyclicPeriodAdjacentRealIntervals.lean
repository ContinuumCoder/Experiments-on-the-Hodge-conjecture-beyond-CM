import MumfordUpstream.CyclicPeriodAdjacentDeckPairing
import MumfordUpstream.CyclicPeriodRealIntervals

/-! Actual compact lifts and a nonzero half-turn pairing for consecutive
real Gaussian branch intervals. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev X (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p hp)

theorem exists_unbranchedCover_over_parameter
    (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ) (ht : t ∉ range p) :
    ∃ x : unbranchedCover b p, x.val.1 = t := by
  let v := (coverBranchPolynomial b p).eval t
  have hV : v ≠ 0 := unbranched_coverEvaluation_ne_zero b p t ht
  let z := Complex.exp (Complex.log v / (b.coverDegree : ℂ))
  have hD : (b.coverDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hZ : z^b.coverDegree = v := by
    dsimp only [z]
    have hMul : (b.coverDegree : ℂ) * (Complex.log v / (b.coverDegree : ℂ)) =
        Complex.log v := by field_simp
    rw [← Complex.exp_nat_mul,hMul,Complex.exp_log hV]
  exact ⟨⟨(t,z),ht,hZ⟩,rfl⟩

/-- Lift the real linear interval to the native closed compact
curve, using its actual unbranched chart at the midpoint. -/
theorem exists_compactPeriod_linear_interval
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i j : IncidenceIndex) (σ : ℝ) (hJ : p i+(σ : ℂ) = p j)
    (hOpen : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*σ ∉ range p) :
    ∃ a : TopCat.I ⟶ X b p hp, ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i+(t.down.val : ℂ)*σ) := by
  let t (v : ℝ) : ℂ := p i+(v : ℂ)*σ
  let m : Ioo (0 : ℝ) 1 := ⟨1/2,by norm_num⟩
  obtain ⟨x,hx⟩ := exists_unbranchedCover_over_parameter b p (t m.val) (hOpen m.val m.property)
  obtain ⟨a,_,_,_,ha,_,_⟩ := exists_compactPeriod_ramified_interval b p hp i j t
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (by simp [t]) (by simpa [t] using hJ) hOpen m x hx 1 (one_pow _)
  exact ⟨a,ha⟩

/-- Opposite branch-free linear segments at any finite Gaussian
branch produce a pair of actual compact interval differences whose
native Poincaré pairing is nonzero. -/
theorem exists_compactGaussian_linear_adjacent_pairing
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i j k : IncidenceIndex)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (hOpenJ : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*σ ∉ range p)
    (hOpenK : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*η ∉ range p) :
    ∃ (a l : TopCat.I ⟶ X .gaussian p hp) (n : ℕ),
      (∀ t : TopCat.I,
        schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (a t) =
          finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) ∧
      (∀ t : TopCat.I,
        schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (l t) =
          finiteParameterPoint (p i+(t.down.val : ℂ)*η)) ∧
      let c := a ≫ stabilizerDeck .gaussian p hp i 2
      let l' := l ≫ stabilizerDeck .gaussian p hp i n
      let k' := l ≫ stabilizerDeck .gaussian p hp i (n+2)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection .gaussian p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_compactPeriod_linear_interval .gaussian p hp i j σ hJ hOpenJ
  obtain ⟨l,hl⟩ := exists_compactPeriod_linear_interval .gaussian p hp i k η hK hOpenK
  obtain ⟨n,h⟩ := exists_compactGaussian_adjacent_deck_pairing p hp i j k σ η hσ hη hJ hK a l ha hl
  exact ⟨a,l,n,ha,hl,h⟩

#print axioms exists_compactGaussian_linear_adjacent_pairing

end

end MumfordUpstream.CyclicPeriodCompactCurve
