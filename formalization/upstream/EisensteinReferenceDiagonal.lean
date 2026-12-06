import MumfordUpstream.EisensteinReferenceIntervals
import MumfordUpstream.EisensteinNativeDiagonalReduction
import MumfordUpstream.EisensteinSecondTranslateDiagonal
import MumfordUpstream.EisensteinIntervalNativeDeterminant
import MumfordUpstream.CyclicPeriodIntervalBasis

/-! Exact diagonal entries of the projected pairing of the six
oriented intervals on the reference Eisenstein curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Mumford.TwistedPairing
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev b := CoverType.eisenstein
private abbrev p := eisensteinReferenceBranch
private abbrev hp := eisensteinReferenceBranch_injective
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev D := eisensteinReferenceDeck
private abbrev u := eisensteinReferenceRationalInterval
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev s : ℚ := (polarBoxOrientationScale : ℚ)

theorem compactPeriodEisenstein_difference_pushforward
    {p : IncidenceIndex → ℂ} {hp : Function.Injective p}
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp)) (n : ℕ)
    (h₀ : (a ≫ compactPeriodPositiveDeck b p hp 2) 0 = a 0)
    (h₁ : (a ≫ compactPeriodPositiveDeck b p hp 2) 1 = a 1)
    (he₀ : (a ≫ compactPeriodPositiveDeck b p hp (n+2)) 0 = (a ≫ compactPeriodPositiveDeck b p hp n) 0)
    (he₁ : (a ≫ compactPeriodPositiveDeck b p hp (n+2)) 1 = (a ≫ compactPeriodPositiveDeck b p hp n) 1) :
    let E := compactPeriodPositiveDeck b p hp
    singularHomologyPushforward (R := ℚ) (E n) 1
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (E 2) h₀ h₁)) =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) (a ≫ E n) (a ≫ E (n+2)) he₀ he₁) := by
  intro E
  have hEq : a ≫ E (n+2) = (a ≫ E n) ≫ E 2 := by rw [Category.assoc,← compactPeriodPositiveDeck_add]
  have hComm : E 2 ≫ E n = E n ≫ E 2 := by
    rw [← compactPeriodPositiveDeck_add,← compactPeriodPositiveDeck_add,Nat.add_comm 2 n]
  have h (c : TopCat.I ⟶ _) (he : c = (a ≫ E n) ≫ E 2)
      (e₀ : c 0 = (a ≫ E n) 0) (e₁ : c 1 = (a ≫ E n) 1) :
      singularHomologyPushforward (R := ℚ) (E n) 1
        (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (E 2) h₀ h₁)) =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) (a ≫ E n) c e₀ e₁) := by
    subst c
    exact periodEdgeDifference_pushforward (K := ℚ) a (E 2) (E 2) (E n) hComm h₀ h₁ e₀ e₁
  exact h _ hEq he₀ he₁

private theorem reference_diagonal_rational_first (i : Fin 6) :
    compactPeriodCurveIntersection b p hp (u i) (singularHomologyPushforward (R := ℚ) (D 1) 1 (u i)) =
      -(if i.val < 4 then s else 0)-(if i.val+1 < 4 then s else 0) := by
  let a := eisensteinReferencePath i
  let j := eisensteinReferenceLeft i
  let k := eisensteinReferenceRight i
  have h₀ := eisensteinReferenceDeckTwo_left i
  have h₁ := eisensteinReferenceDeckTwo_right i
  have hComp : D 3 = D 2 ≫ D 1 := compactPeriodPositiveDeck_add b p hp 2 1
  have hE (t : TopCat.I) (he : D 2 (a t) = a t) : (a ≫ D 3) t = (a ≫ D 1) t :=
    (ConcreteCategory.congr_hom hComp (a t)).trans (congrArg (D 1) he)
  have hPush := compactPeriodEisenstein_difference_pushforward a 1 h₀ h₁ (hE 0 h₀) (hE 1 h₁)
  have hk : p j+(1 : ℝ) = p k := by simp [j,k]
  have hProj (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p j+(t.down.val : ℂ)*(1 : ℝ)) := by
    rw [show p j = (i.val : ℂ) from eisensteinReferenceBranch_left i,Complex.ofReal_one,mul_one]
    exact eisensteinReferencePath_projection i t
  have hFree (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : p j+(t : ℂ)*(1 : ℝ) ∉ Set.range p := by
    simpa [j] using eisensteinReference_interior_branchFree i t ht
  have h := compactEisenstein_firstTranslate_diagonal p hp j k a 1 (by norm_num) hk hProj hFree
    h₀ h₁ (hE 0 h₀) (hE 1 h₁)
  have hj : eisensteinBranchSimple j = decide (i.val < 4) := by
    simp [j,eisensteinReferenceBranch_simple,eisensteinReferenceLeft]
  have hk' : eisensteinBranchSimple k = decide (i.val+1 < 4) := by
    simp [k,eisensteinReferenceBranch_simple,eisensteinReferenceRight]
  change compactPeriodCurveIntersection b p hp (u i) _ = _ at h
  change singularHomologyPushforward (R := ℚ) (D 1) 1 (u i) = _ at hPush
  rw [hPush,h,hj,hk']
  simp

private theorem reference_diagonal_rational_second (i : Fin 6) :
    compactPeriodCurveIntersection b p hp (u i) (singularHomologyPushforward (R := ℚ) (D 2) 1 (u i)) = -s := by
  obtain ⟨F,hF,hSide,hPr⟩ := eisensteinReferencePath_square i
  exact compactEisenstein_secondTranslate_diagonal_of_square p hp (eisensteinReferenceLeft i)
    (eisensteinReferenceRight i) (i.val : ℝ) 1 1 (by norm_num) (by norm_num)
    (by simp) (by push_cast; simp) (eisensteinReferencePath i)
    (fun t => by simpa using eisensteinReferencePath_projection i t) F hF hSide hPr
    (eisensteinReferenceDeckTwo_left i) (eisensteinReferenceDeckTwo_right i)

theorem eisensteinReference_diagonal (K : Subfield ℂ) (z : K) (hz : z^2-z+1=0) (i : Fin 6) :
    compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i i =
      (-(algebraMap ℚ K s)/2)*eisensteinIntervalDiagonal z i.val := by
  unfold compactPeriodIntervalPairingMatrix
  rw [Matrix.of_apply,compactEisensteinProjectedDiagonal_eq_two_rational_pairings p hp K z hz (u i)]
  change (2*z-1)/6 * (algebraMap ℚ K (compactPeriodCurveIntersection b p hp (u i)
      (singularHomologyPushforward (R := ℚ) (D 1) 1 (u i))) +
    algebraMap ℚ K (compactPeriodCurveIntersection b p hp (u i)
      (singularHomologyPushforward (R := ℚ) (D 2) 1 (u i)))) = _
  have h₁ := reference_diagonal_rational_first i
  have h₂ := reference_diagonal_rational_second i
  rw [h₁,h₂]
  unfold eisensteinIntervalDiagonal
  by_cases h : i.val+1 < 4
  · have hi : i.val < 4 := by omega
    simp [h,hi]
    ring
  · by_cases hi : i.val < 4 <;> simp [h,hi] <;> ring

#print axioms eisensteinReference_diagonal

end

end MumfordUpstream.CyclicPeriodCompactCurve
