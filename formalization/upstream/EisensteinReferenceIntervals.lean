import MumfordUpstream.CyclicPeriodAdjacentRealIntervals
import MumfordUpstream.CyclicPeriodCharacterIntersectionSupport
import MumfordUpstream.CyclicPeriodDisplacedBase
import MumfordUpstream.PeriodDisplacedCycle
import MumfordUpstream.EisensteinFirstTranslateDiagonal

/-! The reference Eisenstein curve places its four simple branch
values before its four double branch values on the real line. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev b := CoverType.eisenstein
private abbrev e : IncidenceIndex ≃ Fin 8 := (Equiv.sumComm _ _).trans finSumFinEquiv

def eisensteinReferenceBranch (i : IncidenceIndex) : ℂ := ((e i).val : ℂ)

theorem eisensteinReferenceBranch_injective : Function.Injective eisensteinReferenceBranch :=
  fun _ _ h => e.injective (Fin.ext (Nat.cast_injective h))

private abbrev p := eisensteinReferenceBranch
private abbrev hp := eisensteinReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)

def eisensteinReferenceLeft (j : Fin 6) : IncidenceIndex := e.symm ⟨j.val,by omega⟩
def eisensteinReferenceRight (j : Fin 6) : IncidenceIndex := e.symm ⟨j.val+1,by omega⟩

@[simp] theorem eisensteinReferenceBranch_left (j : Fin 6) : p (eisensteinReferenceLeft j) = (j.val : ℂ) := by
  simp [eisensteinReferenceBranch,eisensteinReferenceLeft]

@[simp] theorem eisensteinReferenceBranch_right (j : Fin 6) : p (eisensteinReferenceRight j) = (j.val : ℂ)+1 := by
  simp [eisensteinReferenceBranch,eisensteinReferenceRight]

theorem eisensteinReferenceBranch_simple {i : IncidenceIndex} :
    eisensteinBranchSimple i = decide ((e i).val < 4) := by
  cases i <;> simp [e,eisensteinBranchSimple,finSumFinEquiv] <;> omega

theorem eisensteinReference_interior_branchFree (j : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (j.val : ℂ)+(t : ℂ) ∉ range p := by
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

private theorem eisensteinReferencePath_exists (j : Fin 6) :
    ∃ a : TopCat.I ⟶ X,
      (∀ s : TopCat.I, π (a s) = finiteParameterPoint ((j.val : ℂ)+(s.down.val : ℂ))) ∧
      ∃ F : C(closedIntervalSquare,X),
        periodSquareSlice F 0 = a ∧
        (∀ v : unitInterval, periodSquareSlice F v 0 = a 0 ∧ periodSquareSlice F v 1 = a 1) ∧
        ∀ s : closedIntervalSquare, π (F s) =
          finiteParameterPoint (displacedRealInterval (j.val : ℝ) 1 1 s.val) := by
  let t (s : ℝ) : ℂ := (j.val : ℂ)+(s : ℂ)
  let c : Ioo (0 : ℝ) 1 := ⟨1/2,by norm_num⟩
  have hFree (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : t s ∉ range p :=
    eisensteinReference_interior_branchFree j s hs
  obtain ⟨x,hx⟩ := exists_unbranchedCover_over_parameter b p (t c.val) (hFree c.val c.property)
  obtain ⟨a,lift,_,hA,ha,_,_⟩ := exists_compactPeriod_ramified_interval b p hp
    (eisensteinReferenceLeft j) (eisensteinReferenceRight j) t
    (continuous_const.add Complex.continuous_ofReal) (by simp [t]) (by simp [t]) hFree c x hx ζ hζ
  let g : C(unitInterval,X) := a.hom.comp ⟨ULift.up,continuous_uliftUp⟩
  have hLift (s : Ioo (0 : ℝ) 1) : (lift s).val.1 = (j.val : ℂ)+(s.val : ℂ)*(1 : ℝ) := by
    have h := ha (ULift.up ⟨s.val,Ioo_subset_Icc_self s.property⟩)
    rw [hA,compactPeriodProjection_pathInclusion] at h
    simpa [t] using finiteParameterPoint_injective h
  obtain ⟨F,hF₀,hF₁,hPF⟩ := exists_compactPeriod_displaced_realInterval b p hp
    (fun i => Complex.natCast_im (e i).val) (j.val : ℝ) 1 1 (by norm_num)
    (fun s hs => by simpa using hFree s hs) g lift (by simpa using hLift) hA c
  have hBottom : periodSquareSlice F 0 = a := by
    apply TopCat.ext
    intro s
    exact hF₀ s.down
  exact ⟨a,ha,F,hBottom,hF₁,hPF⟩

def eisensteinReferencePath (j : Fin 6) : TopCat.I ⟶ X :=
  Classical.choose (eisensteinReferencePath_exists j)

theorem eisensteinReferencePath_projection (j : Fin 6) (s : TopCat.I) :
    π (eisensteinReferencePath j s) = finiteParameterPoint ((j.val : ℂ)+(s.down.val : ℂ)) :=
  (Classical.choose_spec (eisensteinReferencePath_exists j)).1 s

theorem eisensteinReferencePath_square (j : Fin 6) :
    ∃ F : C(closedIntervalSquare,X),
      periodSquareSlice F 0 = eisensteinReferencePath j ∧
      (∀ v : unitInterval, periodSquareSlice F v 0 = eisensteinReferencePath j 0 ∧
        periodSquareSlice F v 1 = eisensteinReferencePath j 1) ∧
      ∀ s : closedIntervalSquare, π (F s) = finiteParameterPoint (displacedRealInterval (j.val : ℝ) 1 1 s.val) :=
  (Classical.choose_spec (eisensteinReferencePath_exists j)).2

abbrev eisensteinReferenceDeck (n : ℕ) := compactPeriodPositiveDeck b p hp n

theorem eisensteinReferenceDeckTwo_left (j : Fin 6) :
    eisensteinReferenceDeck 2 (eisensteinReferencePath j 0) = eisensteinReferencePath j 0 :=
  eisensteinDeck_two_fixes_branch p hp (eisensteinReferenceLeft j) _
    (by simpa using eisensteinReferencePath_projection j 0)

theorem eisensteinReferenceDeckTwo_right (j : Fin 6) :
    eisensteinReferenceDeck 2 (eisensteinReferencePath j 1) = eisensteinReferencePath j 1 :=
  eisensteinDeck_two_fixes_branch p hp (eisensteinReferenceRight j) _
    (by simpa using eisensteinReferencePath_projection j 1)

def eisensteinReferenceRationalInterval (j : Fin 6) : compactPeriodRationalH1 b p hp :=
  ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ)
    (eisensteinReferencePath j) (eisensteinReferenceDeck 2)
    (eisensteinReferenceDeckTwo_left j) (eisensteinReferenceDeckTwo_right j))

private def U (j : Fin 6) : Opens (schemeComplexPoints compactPeriodParameterLine) :=
  ⟨finiteParameterPoint '' (Complex.re ⁻¹' Ioo ((j.val : ℝ)-1/4) ((j.val : ℝ)+5/4)),
    finiteParameterPoint_isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)⟩

private theorem hU (j : Fin 6) (s : TopCat.I) : π (eisensteinReferencePath j s) ∈ U j := by
  rw [eisensteinReferencePath_projection]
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
    linarith only [hR,hi.1,hj.2]

theorem eisensteinReferenceInterval_intersection_far (K : Subfield ℂ) (z w : K)
    (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
        ((1 : K) ⊗ₜ[ℚ] eisensteinReferenceRationalInterval i))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ w
        ((1 : K) ⊗ₜ[ℚ] eisensteinReferenceRationalInterval j)) = 0 :=
  compactPeriodProjectedIntervalIntersection_disjoint b p hp K (U i) (U j) (hDisjoint i j hij)
    ζ hζ z w (eisensteinReferencePath i) (eisensteinReferencePath j) (hU i) (hU j)
    (eisensteinReferenceDeckTwo_left i) (eisensteinReferenceDeckTwo_right i)
    (eisensteinReferenceDeckTwo_left j) (eisensteinReferenceDeckTwo_right j)

#print axioms eisensteinReferencePath_square
#print axioms eisensteinReferenceInterval_intersection_far

end

end MumfordUpstream.CyclicPeriodCompactCurve
