import MumfordUpstream.CyclicPeriodBranchStabilizer
import MumfordUpstream.CyclicPeriodIntervalLift
import MumfordUpstream.PeriodEdgeDifference

/-! Actual compact singular classes supported above intervals connecting
finite branch values. Squaring the deck generator fixes both endpoints,
so the difference of the two lifts admits the primitive projection. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

theorem compactPeriodSquaredDeck_ramification (i : IncidenceIndex) (z : ℂ)
    (hz : z ^ b.coverDegree = 1) : (z ^ 2) ^ ramificationIndex b i = 1 := by
  have he : branchExponent b i ∣ 2 := by
    cases b <;> cases i
    all_goals first | exact one_dvd 2 | exact (dvd_rfl : (2 : ℕ) ∣ 2)
  obtain ⟨n, hn⟩ := he
  have hExp : 2 * ramificationIndex b i = b.coverDegree * n := by
    rw [hn, ← index_mul_branchExponent b i]
    ac_rfl
  rw [← pow_mul, hExp, pow_mul, hz, one_pow]

/-- An interval with branch-free interior admits a compact singular
edge and the squared deck translate has the same endpoints. -/
theorem exists_compactPeriod_ramified_interval (i j : IncidenceIndex)
    (t : ℝ → ℂ) (ht : Continuous t) (h₀ : t 0 = p i) (h₁ : t 1 = p j)
    (hOpen : ∀ s ∈ Ioo (0 : ℝ) 1, t s ∉ range p)
    (s₀ : Ioo (0 : ℝ) 1) (x₀ : unbranchedCover b p) (hx₀ : x₀.val.1 = t s₀.val)
    (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    ∃ (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
      (lift : C((Ioo (0 : ℝ) 1 : Set ℝ), unbranchedCover b p)),
      a (ULift.up ⟨s₀.val, Ioo_subset_Icc_self s₀.property⟩) = compactPeriodPathInclusion b p hp x₀ ∧
      (∀ s : Ioo (0 : ℝ) 1, a (ULift.up ⟨s.val, Ioo_subset_Icc_self s.property⟩) =
        compactPeriodPathInclusion b p hp (lift s)) ∧
      (∀ s : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) =
        finiteParameterPoint (t s.down.val)) ∧
      (compactPeriodDeckPointMap b p hp (z^2) (by rw [pow_right_comm, hz, one_pow]) (a 0) = a 0) ∧
      compactPeriodDeckPointMap b p hp (z^2) (by rw [pow_right_comm, hz, one_pow]) (a 1) = a 1 := by
  obtain ⟨g,lift,hlift,hg,hπ⟩ :=
    exists_compactPeriod_interval_lift b p hp zero_lt_one t ht hOpen s₀ x₀ hx₀
  let a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp) :=
    TopCat.ofHom ⟨fun s => g s.down, g.continuous.comp continuous_uliftDown⟩
  have hP (s : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) =
      finiteParameterPoint (t s.down.val) := hπ s.down
  refine ⟨a,lift,(hg s₀).trans (congrArg (compactPeriodPathInclusion b p hp) hlift),
    hg,hP,?_,?_⟩
  · apply compactPeriod_branchPoint_fixed b p hp i (a 0) _ (z^2)
      (compactPeriodSquaredDeck_ramification b i z hz)
    exact (hP 0).trans (congrArg finiteParameterPoint h₀)
  · apply compactPeriod_branchPoint_fixed b p hp j (a 1) _ (z^2)
      (compactPeriodSquaredDeck_ramification b j z hz)
    exact (hP 1).trans (congrArg finiteParameterPoint h₁)

/-- The original Gaussian or Eisenstein curve now supplies a primitive
cycle, as the inverse-character projection of a closed difference of
two compact interval edges. -/
theorem exists_compactPeriod_ramified_interval_cycle (i j : IncidenceIndex)
    (t : ℝ → ℂ) (ht : Continuous t) (h₀ : t 0 = p i) (h₁ : t 1 = p j)
    (hOpen : ∀ s ∈ Ioo (0 : ℝ) 1, t s ∉ range p)
    (s₀ : Ioo (0 : ℝ) 1) (x₀ : unbranchedCover b p) (hx₀ : x₀.val.1 = t s₀.val)
    (K : Subfield ℂ) (z : K) (hz : (z : ℂ) ^ b.coverDegree = 1) :
    ∃ (v : compactPeriodScalarH1 K b p hp) (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
      (d₀ : compactPeriodDeckPointMap b p hp ((z : ℂ)^2) (by rw [pow_right_comm, hz, one_pow])
        (a 0) = a 0)
      (d₁ : compactPeriodDeckPointMap b p hp ((z : ℂ)^2) (by rw [pow_right_comm, hz, one_pow])
        (a 1) = a 1),
      (∀ s : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) =
        finiteParameterPoint (t s.down.val)) ∧
      v = compactPeriodInverseHomologyProjection K b p hp z hz ((1 : K) ⊗ₜ[ℚ]
        ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a
          (compactPeriodDeckPointMap b p hp ((z : ℂ)^2) (by rw [pow_right_comm, hz, one_pow])) d₀ d₁)) ∧
      compactPeriodHomologyDeck K b p hp z hz v = z⁻¹ • v := by
  obtain ⟨a,_,_,_,hP,d₀,d₁⟩ :=
    exists_compactPeriod_ramified_interval b p hp i j t ht h₀ h₁ hOpen s₀ x₀ hx₀ z hz
  refine ⟨_,a,d₀,d₁,hP,rfl,?_⟩
  exact compactPeriodInverseHomologyProjection_eigen K b p hp z hz _

#print axioms exists_compactPeriod_ramified_interval
#print axioms exists_compactPeriod_ramified_interval_cycle

end

end MumfordUpstream.CyclicPeriodCompactCurve
