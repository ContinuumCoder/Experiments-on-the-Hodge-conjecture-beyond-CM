import MumfordUpstream.CyclicPeriodCompactIntervalCycle
import MumfordUpstream.PeriodIntervalCharacterChain

/-! The regularized interval in the manuscript has a representative by
the weighted sum of its actual lifts in the compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private theorem coverDegree_twice_half : 2 * (b.coverDegree / 2) = b.coverDegree := by
  cases b <;> decide

private theorem deckPoint_square (z : ℂ) (hz : z ^ b.coverDegree = 1) :
    compactPeriodDeckPointMap b p hp z hz ≫ compactPeriodDeckPointMap b p hp z hz =
      compactPeriodDeckPointMap b p hp (z^2) (by rw [pow_right_comm, hz, one_pow]) := by
  rw [← schemeComplexPointsFunctor.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  change (compactPeriodDeck b p hp z hz).hom ≫ (compactPeriodDeck b p hp z hz).hom =
    (compactPeriodDeck b p hp (z^2) (by rw [pow_right_comm, hz, one_pow])).hom
  simpa only [Iso.trans_hom, pow_two] using congrArg Iso.hom (compactPeriodDeck_trans b p hp z z hz hz)

theorem compactPeriodDeckPoint_projection (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (x : schemeComplexPoints (compactPeriodOver b p hp)) :
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (compactPeriodDeckPointMap b p hp z hz x) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x := by
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom x) = _
  rw [← schemeComplexPoints.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  exact compactPeriodDeck_over b p hp z hz

theorem periodEdgeIterate_projection (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (z : ℂ) (hz : z ^ b.coverDegree = 1) (k : ℕ) (s : TopCat.I) :
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (periodEdgeIterate a (compactPeriodDeckPointMap b p hp z hz) k s) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) := by
  let d := compactPeriodDeckPointMap b p hp z hz
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp) ((d.hom^[k]) (a s)) = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := compactPeriodDeckPoint_projection b p hp z hz ((d.hom^[k]) (a s))
    exact h.trans ih

/-- The compact primitive cycle is a literal character sum of singular
edges. All edges in that representative project to the original path. -/
theorem exists_compactPeriod_regularizedInterval (i j : IncidenceIndex)
    (t : ℝ → ℂ) (ht : Continuous t) (h₀ : t 0 = p i) (h₁ : t 1 = p j)
    (hOpen : ∀ s ∈ Ioo (0 : ℝ) 1, t s ∉ range p)
    (s₀ : Ioo (0 : ℝ) 1) (x₀ : unbranchedCover b p) (hx₀ : x₀.val.1 = t s₀.val)
    (K : Subfield ℂ) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) :
    ∃ (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
      (Z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := K)
        (schemePointSpace (compactPeriodOver b p hp))) 1),
      Z.val = (b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree, z^k •
        periodEdge (R := K) (periodEdgeIterate a (compactPeriodDeckPointMap b p hp z
          (congrArg Subtype.val hz.pow_eq_one)) k) ∧
      ∀ (k : ℕ) (s : TopCat.I), schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (periodEdgeIterate a (compactPeriodDeckPointMap b p hp z
          (congrArg Subtype.val hz.pow_eq_one)) k s) = finiteParameterPoint (t s.down.val) := by
  have hzC : (z : ℂ) ^ b.coverDegree = 1 := congrArg Subtype.val hz.pow_eq_one
  have hNe : z^2 ≠ 1 := by
    intro e
    have h := Nat.le_of_dvd (by decide : 0 < 2) (hz.dvd_of_pow_eq_one 2 e)
    cases b <;> norm_num [CoverType.coverDegree] at h
  let d := compactPeriodDeckPointMap b p hp z hzC
  obtain ⟨a,_,_,_,hP,ha₀,ha₁⟩ :=
    exists_compactPeriod_ramified_interval b p hp i j t ht h₀ h₁ hOpen s₀ x₀ hx₀ z hzC
  have hE (s : TopCat.I) : d (d (a s)) =
      compactPeriodDeckPointMap b p hp ((z : ℂ)^2) (by rw [pow_right_comm,hzC,one_pow]) (a s) :=
    ConcreteCategory.congr_hom (deckPoint_square b p hp z hzC) (a s)
  have hOrder : z ^ (2 * (b.coverDegree / 2)) = 1 := by
    rw [coverDegree_twice_half b]
    exact hz.pow_eq_one
  let Z := primitiveIntervalCharacterCycle a d z (b.coverDegree / 2) hNe hOrder
    ((hE 0).trans ha₀) ((hE 1).trans ha₁)
  refine ⟨a,Z,?_,fun k s => (periodEdgeIterate_projection b p hp a z hzC k s).trans (hP s)⟩
  dsimp only [Z, primitiveIntervalCharacterCycle]
  rw [coverDegree_twice_half b]

#print axioms exists_compactPeriod_regularizedInterval

/-- Every deck translate of one lifted closed interval is disjoint from
every deck translate of another when their closed base paths are disjoint. -/
theorem disjoint_regularizedInterval_edges
    (a c : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (t u : TopCat.I → ℂ) (hd : Disjoint (range t) (range u))
    (hA : ∀ s, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) = finiteParameterPoint (t s))
    (hC : ∀ s, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c s) = finiteParameterPoint (u s))
    (k l : ℕ) :
    Disjoint (range (periodEdgeIterate a (compactPeriodDeckPointMap b p hp z hz) k))
      (range (periodEdgeIterate c (compactPeriodDeckPointMap b p hp z hz) l)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,rfl⟩ ⟨r,hr⟩
  have hE := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hr
  rw [periodEdgeIterate_projection, periodEdgeIterate_projection, hA, hC] at hE
  exact Set.disjoint_left.mp hd (mem_range_self s) ⟨r, finiteParameterPoint_injective hE⟩

#print axioms disjoint_regularizedInterval_edges

end

end MumfordUpstream.CyclicPeriodCompactCurve
