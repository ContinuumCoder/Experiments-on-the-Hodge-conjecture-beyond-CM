import MumfordUpstream.GaussianReferenceAdjacent
import MumfordUpstream.GaussianIntervalDiagonalPairing
import MumfordUpstream.GaussianIntervalIntersectionDeterminant

/-! Intersections and the determinant of the six consecutive closed intervals
on the Gaussian reference curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev b := CoverType.gaussian
private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ ^ b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev f := compactPeriodDeckPointMap b p hp ζ hζ
private abbrev u := gaussianReferenceRationalInterval
private abbrev D := (singularHomologyPushforward (R := ℚ) f 1).hom
private abbrev I := compactPeriodCurveIntersection b p hp
private abbrev m : ℚ := -(polarBoxOrientationScale : ℚ)

private theorem hm : m ≠ 0 :=
  neg_ne_zero.mpr (Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero)

private theorem stab_one (i : IncidenceIndex) : stabilizerDeck b p hp i 1 = f := by
  rw [gaussianReferenceStabilizerDeck]
  have congrDeck {x y : ℂ} (hx : x^b.coverDegree = 1) (hy : y^b.coverDegree = 1) (h : x=y) :
      compactPeriodDeckPointMap b p hp x hx = compactPeriodDeckPointMap b p hp y hy := by
    subst y
    rfl
  exact congrDeck _ hζ (pow_one _)

private theorem halfTurn_eq : f ≫ f = gaussianReferenceHalfTurn := by
  let i := gaussianReferenceLeft 0
  calc
    f ≫ f = stabilizerDeck b p hp i 1 ≫ stabilizerDeck b p hp i 1 :=
      congrArg₂ (· ≫ ·) (stab_one i).symm (stab_one i).symm
    _ = stabilizerDeck b p hp i 2 := (stabilizerDeck_add b p hp i 1 1).symm
    _ = gaussianReferenceHalfTurn := gaussianReferenceStabilizerDeck i 2

theorem gaussianReferenceInterval_halfTurn_neg (i : Fin 6) : (D^2) (u i) = -u i := by
  have h {g : _} (e : g = gaussianReferenceHalfTurn)
      (h₀ : g (gaussianReferencePath i 0) = gaussianReferencePath i 0)
      (h₁ : g (gaussianReferencePath i 1) = gaussianReferencePath i 1) :
      ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ)
        (gaussianReferencePath i) g h₀ h₁) = u i := by subst g; rfl
  have h₀ := halfTurn_eq.symm ▸ gaussianReferenceHalfTurn_left i
  have h₁ := halfTurn_eq.symm ▸ gaussianReferenceHalfTurn_right i
  have hAnti := gaussianIntervalDifference_halfTurn_neg p hp ζ hζ (gaussianReferencePath i) h₀ h₁
  dsimp only at hAnti
  rwa [h halfTurn_eq h₀ h₁] at hAnti

theorem gaussianReferenceInterval_neighbouringPairings_sq (i j : Fin 6) (hij : j.val = i.val+1) :
    (I (u i) (u j))^2 = m^2 ∧ (I (u i) (D (u j)))^2 = m^2 := by
  let k := gaussianReferenceRight i
  have h₀ := gaussianReferenceAdjacentDeck_pairing_sq i j hij 0
  have h₁ := gaussianReferenceAdjacentDeck_pairing_sq i j hij 1
  have hf₀ : singularHomologyPushforward (R := ℚ) (stabilizerDeck b p hp k 0) 1 (u j) = u j := by
    rw [stabilizerDeck_zero]
    simp [singularHomologyPushforward, simplicialHomologyPushforward, simplicialScalarChainMap]
  have hf₁ : singularHomologyPushforward (R := ℚ) (stabilizerDeck b p hp k 1) 1 (u j) = D (u j) :=
    congrArg (fun g => singularHomologyPushforward (R := ℚ) g 1 (u j)) (stab_one k)
  change (I (singularHomologyPushforward (R := ℚ) (stabilizerDeck b p hp k 0) 1 (u j)) (u i))^2 = _ at h₀
  change (I (singularHomologyPushforward (R := ℚ) (stabilizerDeck b p hp k 1) 1 (u j)) (u i))^2 = _ at h₁
  rw [hf₀] at h₀
  rw [hf₁] at h₁
  constructor
  · exact (congrArg (· ^ (2 : ℕ)) (gaussianRationalIntersection_swap p hp (u i) (u j))).trans
      ((neg_sq _).trans (h₀.trans (neg_sq _).symm))
  · exact (congrArg (· ^ (2 : ℕ)) (gaussianRationalIntersection_swap p hp (u i) (D (u j)))).trans
      ((neg_sq _).trans (h₁.trans (neg_sq _).symm))

theorem gaussianReferenceInterval_diagonalPairing (i : Fin 6) : I (u i) (D (u i)) = 2*m := by
  let a := gaussianReferencePath i
  let l := gaussianReferenceLeft i
  let r := gaussianReferenceRight i
  let d := stabilizerDeck b p hp l
  have h1 : d 1 = f := stab_one l
  have h2 : d 2 = gaussianReferenceHalfTurn := gaussianReferenceStabilizerDeck l 2
  have h3 : d 1 ≫ d 2 = d 3 := (stabilizerDeck_add b p hp l 1 2).symm
  have hComm : d 2 ≫ d 1 = d 1 ≫ d 2 :=
    (stabilizerDeck_add b p hp l 2 1).symm.trans (stabilizerDeck_add b p hp l 1 2)
  have h03 : (d 2) (a 0) = a 0 := h2.symm ▸ gaussianReferenceHalfTurn_left i
  have h13 : (d 2) (a 1) = a 1 := h2.symm ▸ gaussianReferenceHalfTurn_right i
  have h03' : (a ≫ d 3) 0 = (a ≫ d 1) 0 := by
    rw [← h3,← hComm]
    exact congrArg (d 1).hom h03
  have h13' : (a ≫ d 3) 1 = (a ≫ d 1) 1 := by
    rw [← h3,← hComm]
    exact congrArg (d 1).hom h13
  have hAr : p l + ((1 : ℝ) : ℂ) = p r :=
    (congrArg (· + ((1 : ℝ) : ℂ)) (gaussianReferenceBranch_left i)).trans
      ((by norm_num : (i.val : ℂ) + ((1 : ℝ) : ℂ) = (i.val : ℂ) + 1).trans
        (gaussianReferenceBranch_right i).symm)
  have hProj (s : TopCat.I) :
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a s) =
        finiteParameterPoint (p l + (s.down.val : ℂ) * (1 : ℝ)) :=
    (gaussianReferencePath_projection i s).trans
      (congrArg finiteParameterPoint (by rw [show p l = (i.val : ℂ) from gaussianReferenceBranch_left i,
        Complex.ofReal_one,mul_one]))
  have hFree (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      p l + (t : ℂ) * (1 : ℝ) ∉ Set.range p := by
    rw [show p l = (i.val : ℂ) from gaussianReferenceBranch_left i,Complex.ofReal_one,mul_one]
    exact gaussianReference_interior_branchFree i t ht
  have hU : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (d 2) h03 h13) = u i := by
    unfold u gaussianReferenceRationalInterval
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change periodEdge (R := ℚ) (a ≫ d 2) - periodEdge (R := ℚ) a =
      periodEdge (R := ℚ) (a ≫ gaussianReferenceHalfTurn) - periodEdge (R := ℚ) a
    rw [h2]
  have hrot (t : TopCat.I) (ht : (d 2) (a t) = a t) : (d 2) ((a ≫ d 1) t) = (a ≫ d 1) t :=
    (ConcreteCategory.congr_hom hComm (a t)).symm.trans (congrArg (d 1).hom ht)
  have hPush := periodEdgeDifference_pushforward (K := ℚ) a (d 2) (d 2) (d 1) hComm
    h03 h13 (hrot 0 h03) (hrot 1 h13)
  have hV : ChainRepresentatives.chainClass _ 1
      (periodPathsDifference (R := ℚ) (a ≫ d 1) (a ≫ d 3) h03' h13') = D (u i) := by
    have hEdges : periodEdgeDifference (R := ℚ) (a ≫ d 1) (d 2) (hrot 0 h03) (hrot 1 h13) =
        periodPathsDifference (R := ℚ) (a ≫ d 1) (a ≫ d 3) h03' h13' := by
      apply Subtype.ext
      change periodEdge (R := ℚ) ((a ≫ d 1) ≫ d 2) - periodEdge (R := ℚ) (a ≫ d 1) =
        periodEdge (R := ℚ) (a ≫ d 3) - periodEdge (R := ℚ) (a ≫ d 1)
      rw [Category.assoc,h3]
    refine (congrArg (ChainRepresentatives.chainClass _ 1) hEdges.symm).trans (hPush.symm.trans ?_)
    rw [hU,h1]
  have h := compactGaussian_interval_halfTurn_quarterTurn_pairing p hp l r a 1
    (by norm_num) hAr hProj hFree h03 h13 h03' h13'
  have hU' : ChainRepresentatives.chainClass _ 1
      (periodPathsDifference (R := ℚ) a (a ≫ d 2) h03 h13) = u i := hU
  exact (congrArg₂ I hU' hV).symm.trans (by simpa only [m,mul_neg,neg_mul] using h)

theorem gaussianReferenceIntervalPairingMatrix_far (K : Subfield ℂ) (z : K) (i j : Fin 6)
    (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i j = 0 := by
  unfold compactPeriodIntervalPairingMatrix
  rw [Matrix.of_apply]
  exact gaussianReferenceInterval_intersection_far K z⁻¹ z i j hij

theorem gaussianReferenceIntervalPairingMatrix_det (K : Subfield ℂ) (z : K) (hSq : z^2 = -1) :
    (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det = (algebraMap ℚ K m)^6 / 8 :=
  gaussianIntervalDeterminant_of_rationalPairs p hp ζ hζ K z hSq u m hm
    gaussianReferenceInterval_halfTurn_neg gaussianReferenceInterval_diagonalPairing gaussianReferenceInterval_neighbouringPairings_sq (gaussianReferenceIntervalPairingMatrix_far K z)

#print axioms gaussianReferenceIntervalPairingMatrix_det

end

end MumfordUpstream.CyclicPeriodCompactCurve
