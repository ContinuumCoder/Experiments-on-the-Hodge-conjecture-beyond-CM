import MumfordUpstream.CyclicPeriodAdjacentDeckPairing
import MumfordUpstream.CyclicPeriodFiniteComplement
import MumfordUpstream.GaussianParameterUnitBoundary

/-! The four sheets of a branch-free real Gaussian interval have
disjoint interiors on the original compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev b := CoverType.gaussian
private abbrev X (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p hp)

theorem compactPeriodPathInclusion_mem_of_finite_unbranched
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (x : schemeComplexPoints (compactPeriodOver b p hp)) (u : ℂ) (hu : u ∉ range p)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint u) :
    x ∈ range (compactPeriodPathInclusion b p hp) := by
  have hX : x ∈ compactPeriodUnbranchedPointSet b p hp := by
    by_contra he
    change x ∈ (compactPeriodUnbranchedPointSet b p hp)ᶜ at he
    rw [compactPeriodUnbranchedPointSet_complement_eq_fibres] at he
    rcases he with he | he
    · exact (nativeFiniteParameterPoint_ne_infinity u) (hx.symm.trans he)
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp he
      exact hu ⟨k,finiteParameterPoint_injective (hx.symm.trans hk).symm⟩
  obtain ⟨y,hy⟩ := (compactPeriodOpenCoordinateHomeomorph b p hp).surjective ⟨x,hX⟩
  exact ⟨y,congrArg Subtype.val hy⟩

/-- The deck actions with indices in the range from zero to three
are distinct at each unbranched point. -/
theorem gaussianStabilizerDeck_injective_unbranched
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex)
    (x : unbranchedCover b p) (n k : ℕ) (hn : n < 4) (hk : k < 4)
    (h : stabilizerDeck b p hp i n (compactPeriodPathInclusion b p hp x) =
      stabilizerDeck b p hp i k (compactPeriodPathInclusion b p hp x)) : n = k := by
  unfold stabilizerDeck at h
  change schemeComplexPoints.map (compactPeriodDeckOver b p hp (stabilizerScalar b i n) _).hom
      (compactPeriodPathInclusion b p hp x) =
    schemeComplexPoints.map (compactPeriodDeckOver b p hp (stabilizerScalar b i k) _).hom
      (compactPeriodPathInclusion b p hp x) at h
  rw [deckPoint_pathInclusion,deckPoint_pathInclusion] at h
  have hXY := (compactPeriodPathInclusion_isOpenEmbedding b p hp).injective h
  have hVal : x.val.2 ≠ 0 := by
    intro hz
    have h₀ := x.property.2
    rw [hz,zero_pow b.coverDegree_ne_zero] at h₀
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 h₀.symm
  have hScalar : stabilizerScalar b i n = stabilizerScalar b i k :=
    mul_right_cancel₀ hVal (congrArg (fun y : unbranchedCover b p => y.val.2) hXY)
  have hExp : branchExponent b i = 1 := by cases i <;> rfl
  apply (positivePrimitiveDeckRoot_isPrimitive b).pow_inj hn hk
  simpa [stabilizerScalar,hExp] using hScalar

/-- A clipped interior sheet has no point on any other sheet,
including the original branch endpoints. -/
theorem gaussianIntervalOrbit_disjoint_interior
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex)
    (a : TopCat.I ⟶ X p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hUnbranched : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*σ ∉ range p)
    (n k : ℕ) (hn : n < 4) (hk : k < 4) (hnk : n ≠ k)
    (s t : unitInterval) (hs : 0 < s.val) (ht : t.val < 1) (hst : s ≤ t) :
    Disjoint (range (a ≫ stabilizerDeck b p hp i n))
      (range (affineTimePath s t ≫ a ≫ stabilizerDeck b p hp i k)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,rfl⟩ ⟨w,hw⟩
  let w' := affineTimePath s t w
  let d := stabilizerDeck b p hp i
  change d k (a w') = d n (a v) at hw
  have hπ (j : ℕ) (c : X p hp) :
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (d j c) =
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) c :=
    compactPeriodDeckPoint_projection b p hp _ _ c
  have he := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hw
  rw [hπ,hπ,ha,ha] at he
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have hwv : w' = v := congrArg ULift.up
    (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hσ' (add_left_cancel
      (finiteParameterPoint_injective he)))))
  have hInterior : w'.down.val ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := affineTimePath_between s t hst w
    change s.val ≤ w'.down.val at h₁
    change w'.down.val ≤ t.val at h₂
    exact ⟨hs.trans_le h₁,h₂.trans_lt ht⟩
  obtain ⟨x,hx⟩ := compactPeriodPathInclusion_mem_of_finite_unbranched b p hp (a w') _
    (hUnbranched w'.down.val hInterior) (ha w')
  rw [← hwv,← hx] at hw
  exact hnk (gaussianStabilizerDeck_injective_unbranched p hp i x n k hn hk hw.symm)

#print axioms gaussianIntervalOrbit_disjoint_interior

end

end MumfordUpstream.CyclicPeriodCompactCurve
