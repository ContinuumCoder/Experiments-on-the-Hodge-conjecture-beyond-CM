import MumfordUpstream.CyclicPeriodBranchDeckOrbit
import MumfordUpstream.CyclicPeriodNeighborRayPlacement

/-! Both ramification orders of the original Eisenstein curve admit
the same signed rational crossing of its deck-square intervals. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev D := compactPeriodPositiveDeck b p hp

/-- The global deck-square is one branch-stabilizer step at a double
branch and two steps at a simple branch. -/
theorem eisenstein_branch_square_step (i : IncidenceIndex) :
    ∃ step : ℕ, 0 < step ∧ 2*step ≤ ramificationIndex b i ∧ branchExponent b i*step = 2 := by
  cases i with
  | inl i =>
    refine ⟨1,by decide,?_,?_⟩ <;>
      norm_num [ramificationIndex,branchExponent,CoverType.firstExponent,b,CoverType.coverDegree]
  | inr i =>
    refine ⟨2,by decide,?_,?_⟩ <;>
      norm_num [ramificationIndex,branchExponent,CoverType.firstExponent,b,CoverType.coverDegree]

private theorem eisenstein_branch_exp_dvd_two (i : IncidenceIndex) :
    branchExponent b i ∣ 2 := by
  cases i <;> norm_num [branchExponent,CoverType.firstExponent,b]

/-- At either simple or double ramification, any two outgoing
opposite straight lifts admit an actual deck alignment with one
signed crossing. The two outer endpoint weights may differ from the
weight of the common branch. -/
theorem exists_compactEisenstein_adjacent_deckSquare_pairing
    (i j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X p hp)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η)) :
    ∃ n : ℕ,
      let c := a ≫ D p hp 2
      let l' := l ≫ D p hp n
      let k' := l ≫ D p hp (n+2)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) =
          (polarBoxOrientationScale : ℚ) := by
  obtain ⟨step,hStep,hm,hDeckSq⟩ := eisenstein_branch_square_step i
  have ha₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a 0) = finiteParameterPoint (p i) :=
    by simpa using hA 0
  have hl₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l 0) = finiteParameterPoint (p i) :=
    by simpa using hL 0
  obtain ⟨v,_,hV⟩ := compactPeriod_branchFiber_deck_transitive b p hp i (l 0) (a 0) hl₀ ha₀
  let l₀ := l ≫ D p hp v
  have hL₀ (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l₀ t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (l t)).trans (hL t)
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i (a 0) ha₀
  have hDiv (d : IncidenceIndex) : branchExponent b d ∣ branchExponent b i*step :=
    hDeckSq.symm ▸ eisenstein_branch_exp_dvd_two d
  obtain ⟨n,_,h₀,h₁,k₀,k₁,hEq⟩ :=
    exists_compactPeriod_adjacent_deck_pairing_of_placement b p hp i j k step hStep hm
      (hDiv j) (hDiv k) σ η hσ hη hJ hK a l₀ hA hL₀ (fun _ => True)
      (usualAdjacentRayPlacement _ step hStep hm) hr u hu hProj hDeck hUnbranched
      hu₀.symm (hV.trans hu₀.symm)
  let d := stabilizerDeck b p hp i
  have hC : d step = D p hp 2 := by
    change stabilizerDeck b p hp i step = compactPeriodPositiveDeck b p hp 2
    rw [← compactPeriodPositiveDeck_of_local,hDeckSq]
  have hD (w : ℕ) : l₀ ≫ d w = l ≫ D p hp (v+branchExponent b i*w) := by
    change (l ≫ compactPeriodPositiveDeck b p hp v) ≫ stabilizerDeck b p hp i w =
      l ≫ compactPeriodPositiveDeck b p hp (v+branchExponent b i*w)
    rw [compactPeriodPositiveDeck_add,compactPeriodPositiveDeck_of_local,← Category.assoc]
  have hN : v+branchExponent b i*(n+step) = (v+branchExponent b i*n)+2 := by
    rw [mul_add,hDeckSq]
    omega
  let hAll (c l' k' : TopCat.I ⟶ X p hp) : Prop :=
    ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) =
          (polarBoxOrientationScale : ℚ)
  have hT : hAll (a ≫ d step) (l₀ ≫ d n) (l₀ ≫ d (n+step)) := ⟨h₀,h₁,k₀,k₁,hEq⟩
  refine ⟨v+branchExponent b i*n,?_⟩
  change hAll (a ≫ D p hp 2) (l ≫ D p hp (v+branchExponent b i*n))
    (l ≫ D p hp ((v+branchExponent b i*n)+2))
  rw [hC,hD n,hD (n+step),hN] at hT
  exact hT

#print axioms exists_compactEisenstein_adjacent_deckSquare_pairing

end

end MumfordUpstream.CyclicPeriodCompactCurve
