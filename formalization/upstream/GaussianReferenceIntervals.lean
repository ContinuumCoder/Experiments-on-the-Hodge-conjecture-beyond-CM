import MumfordUpstream.CyclicPeriodAdjacentRealIntervals
import MumfordUpstream.CyclicPeriodCharacterIntersectionSupport

/-! Six actual closed intervals on one ordered Gaussian reference curve.
Its non-neighbouring intervals lie in disjoint opens of the parameter line. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev b := CoverType.gaussian
private abbrev e : IncidenceIndex ≃ Fin 8 := finSumFinEquiv

/-- A fixed reference with the eight branch values at consecutive integers. -/
def gaussianReferenceBranch (i : IncidenceIndex) : ℂ := ((e i).val : ℂ)

theorem gaussianReferenceBranch_injective : Function.Injective gaussianReferenceBranch :=
  fun _ _ h => e.injective (Fin.ext (Nat.cast_injective h))

private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)

def gaussianReferenceLeft (j : Fin 6) : IncidenceIndex := e.symm ⟨j.val,by omega⟩
def gaussianReferenceRight (j : Fin 6) : IncidenceIndex := e.symm ⟨j.val+1,by omega⟩

@[simp] theorem gaussianReferenceBranch_left (j : Fin 6) :
    p (gaussianReferenceLeft j) = (j.val : ℂ) := by
  simp [gaussianReferenceBranch,gaussianReferenceLeft]

@[simp] theorem gaussianReferenceBranch_right (j : Fin 6) :
    p (gaussianReferenceRight j) = (j.val : ℂ) + 1 := by
  simp [gaussianReferenceBranch,gaussianReferenceRight]

theorem gaussianReference_interior_branchFree (j : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (j.val : ℂ) + (t : ℂ) ∉ range p := by
  rintro ⟨i,hi⟩
  have hv := congrArg Complex.re hi
  change Complex.re ((e i).val : ℂ) = Complex.re ((j.val : ℂ)+(t : ℂ)) at hv
  simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re] at hv
  by_cases h : (e i).val ≤ j.val
  · have hR : ((e i).val : ℝ) ≤ j.val := by exact_mod_cast h
    linarith only [hv,hR,ht.1]
  · have hN : j.val+1 ≤ (e i).val := by omega
    have hR : (j.val : ℝ)+1 ≤ (e i).val := by exact_mod_cast hN
    linarith only [hv,hR,ht.2]

private theorem gaussianReferencePath_exists (j : Fin 6) :
    ∃ a : TopCat.I ⟶ X, ∀ s : TopCat.I, π (a s) = finiteParameterPoint ((j.val : ℂ)+(s.down.val : ℂ)) := by
  obtain ⟨a,ha⟩ := exists_compactPeriod_linear_interval b p hp
    (gaussianReferenceLeft j) (gaussianReferenceRight j) 1 (by simp)
    (by simpa using gaussianReference_interior_branchFree j)
  exact ⟨a,by simpa using ha⟩

def gaussianReferencePath (j : Fin 6) : TopCat.I ⟶ X :=
  Classical.choose (gaussianReferencePath_exists j)

theorem gaussianReferencePath_projection (j : Fin 6) (s : TopCat.I) :
    π (gaussianReferencePath j s) = finiteParameterPoint ((j.val : ℂ)+(s.down.val : ℂ)) :=
  Classical.choose_spec (gaussianReferencePath_exists j) s

private theorem hζ₂ : (ζ^2)^b.coverDegree = 1 := by rw [pow_right_comm,hζ,one_pow]
abbrev gaussianReferenceHalfTurn := compactPeriodDeckPointMap b p hp (ζ^2) hζ₂

theorem gaussianReferenceHalfTurn_left (j : Fin 6) :
    gaussianReferenceHalfTurn (gaussianReferencePath j 0) = gaussianReferencePath j 0 := by
  apply compactPeriod_branchPoint_fixed b p hp (gaussianReferenceLeft j)
    (gaussianReferencePath j 0) (by simpa using gaussianReferencePath_projection j 0) (ζ^2)
    (compactPeriodSquaredDeck_ramification b (gaussianReferenceLeft j) ζ hζ)

theorem gaussianReferenceHalfTurn_right (j : Fin 6) :
    gaussianReferenceHalfTurn (gaussianReferencePath j 1) = gaussianReferencePath j 1 := by
  apply compactPeriod_branchPoint_fixed b p hp (gaussianReferenceRight j)
    (gaussianReferencePath j 1) (by simpa using gaussianReferencePath_projection j 1) (ζ^2)
    (compactPeriodSquaredDeck_ramification b (gaussianReferenceRight j) ζ hζ)

def gaussianReferenceRationalInterval (j : Fin 6) : compactPeriodRationalH1 b p hp :=
  ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ)
    (gaussianReferencePath j) gaussianReferenceHalfTurn
    (gaussianReferenceHalfTurn_left j) (gaussianReferenceHalfTurn_right j))

private def U (j : Fin 6) : Opens (schemeComplexPoints compactPeriodParameterLine) :=
  ⟨finiteParameterPoint '' (Complex.re ⁻¹' Ioo ((j.val : ℝ)-1/4) ((j.val : ℝ)+5/4)),
    finiteParameterPoint_isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)⟩

private theorem hU (j : Fin 6) (s : TopCat.I) : π (gaussianReferencePath j s) ∈ U j := by
  rw [gaussianReferencePath_projection]
  refine ⟨_,?_ ,rfl⟩
  change ((j.val : ℝ)-1/4) < Complex.re ((j.val : ℂ)+(s.down.val : ℂ)) ∧
    Complex.re ((j.val : ℂ)+(s.down.val : ℂ)) < (j.val : ℝ)+5/4
  simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re]
  constructor
  · linarith only [s.down.property.1]
  · linarith only [s.down.property.2]

private theorem hDisjoint (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    Disjoint (U i : Set (schemeComplexPoints compactPeriodParameterLine)) (U j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨t,hi,rfl⟩ := hx
  obtain ⟨w,hj,hw⟩ := hy
  have hwt : w = t := finiteParameterPoint_injective hw
  subst w
  change (i.val : ℝ)-1/4 < t.re ∧ t.re < (i.val : ℝ)+5/4 at hi
  change (j.val : ℝ)-1/4 < t.re ∧ t.re < (j.val : ℝ)+5/4 at hj
  rcases hij with h | h
  · have hR : (i.val : ℝ)+2 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hR,hi.2,hj.1]
  · have hR : (j.val : ℝ)+2 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hR,hj.2,hi.1]

theorem gaussianReferenceInterval_intersection_far (K : Subfield ℂ) (z w : K)
    (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
        ((1 : K) ⊗ₜ[ℚ] gaussianReferenceRationalInterval i))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ w
        ((1 : K) ⊗ₜ[ℚ] gaussianReferenceRationalInterval j)) = 0 :=
  compactPeriodProjectedIntervalIntersection_disjoint b p hp K (U i) (U j) (hDisjoint i j hij)
    ζ hζ z w (gaussianReferencePath i) (gaussianReferencePath j) (hU i) (hU j)
    (gaussianReferenceHalfTurn_left i) (gaussianReferenceHalfTurn_right i)
    (gaussianReferenceHalfTurn_left j) (gaussianReferenceHalfTurn_right j)

#print axioms gaussianReferencePath_projection
#print axioms gaussianReferenceInterval_intersection_far

end

end MumfordUpstream.CyclicPeriodCompactCurve
