import MumfordUpstream.GaussianReferenceIntervals
import MumfordUpstream.PeriodIntervalReversal

/-! The neighbouring entries on the same Gaussian reference curve,
including the two entries related by one deck translate. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev b := CoverType.gaussian
private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
private abbrev u := gaussianReferenceRationalInterval

private theorem gaussianReferenceLeft_eq_right (i j : Fin 6) (hij : j.val = i.val+1) :
    gaussianReferenceLeft j = gaussianReferenceRight i := by
  unfold gaussianReferenceLeft gaussianReferenceRight
  exact congrArg (finSumFinEquiv : IncidenceIndex ≃ Fin 8).symm (Fin.ext hij)

theorem gaussianReferenceStabilizerDeck (i : IncidenceIndex) (n : ℕ) :
    stabilizerDeck b p hp i n =
      compactPeriodDeckPointMap b p hp (ζ^n) (by
        rw [pow_right_comm,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]) := by
  have hExp : branchExponent b i = 1 := by cases i <;> rfl
  unfold stabilizerDeck
  have h : stabilizerScalar b i n = ζ^n := by simp [stabilizerScalar,hExp]
  have hPoint {x y : ℂ} (hx : x^b.coverDegree = 1) (hy : y^b.coverDegree = 1) (he : x=y) :
      compactPeriodDeckPointMap b p hp x hx = compactPeriodDeckPointMap b p hp y hy := by
    subst y
    rfl
  exact hPoint _ _ h

private theorem reverseParameter (s : TopCat.I) :
    ((affineTimePath 1 0) s).down.val = 1-s.down.val := by
  change ((0 : ℝ)-1)*s.down.val+1 = _
  ring

theorem gaussianReferenceAdjacentDeck_pairing_sq (i j : Fin 6) (hij : j.val = i.val+1) (n : ℕ) :
    (compactPeriodCurveIntersection b p hp
      (singularHomologyPushforward (R := ℚ)
        (stabilizerDeck b p hp (gaussianReferenceRight i) n) 1 (u j)) (u i))^2 =
      (polarBoxOrientationScale : ℚ)^2 := by
  let m := gaussianReferenceRight i
  let d := stabilizerDeck b p hp m n
  let g := stabilizerDeck b p hp m 2
  let a := gaussianReferencePath j ≫ d
  let l := affineTimePath 1 0 ≫ gaussianReferencePath i
  have hm : p m = (j.val : ℂ) :=
    (congrArg p (gaussianReferenceLeft_eq_right i j hij).symm).trans (gaussianReferenceBranch_left j)
  have hg : g = gaussianReferenceHalfTurn := gaussianReferenceStabilizerDeck m 2
  have hComm : gaussianReferenceHalfTurn ≫ d = d ≫ g := by
    rw [← hg,← stabilizerDeck_add,← stabilizerDeck_add,Nat.add_comm 2 n]
  have ha (s : TopCat.I) : π (a s) =
      finiteParameterPoint (p m + (s.down.val : ℂ) * (1 : ℝ)) := by
    change π (stabilizerDeck b p hp m n (gaussianReferencePath j s)) = _
    rw [gaussianReferenceStabilizerDeck]
    refine (compactPeriodDeckPoint_projection b p hp _ _ (gaussianReferencePath j s)).trans
      ((gaussianReferencePath_projection j s).trans ?_)
    rw [hm,Complex.ofReal_one,mul_one]
  have hl (s : TopCat.I) : π (l s) =
      finiteParameterPoint (p m + (s.down.val : ℂ) * (-1 : ℝ)) := by
    change π (gaussianReferencePath i ((affineTimePath 1 0) s)) = _
    refine (gaussianReferencePath_projection i ((affineTimePath 1 0) s)).trans ?_
    have hRight' : p m = (i.val : ℂ) + 1 := gaussianReferenceBranch_right i
    rw [reverseParameter,hRight',Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg,
      Complex.ofReal_one]
    congr 1
    ring
  have ha₀ : g (a 0) = a 0 := by
    have h : g (d (gaussianReferencePath j 0)) = d (gaussianReferenceHalfTurn (gaussianReferencePath j 0)) :=
      (ConcreteCategory.congr_hom hComm (gaussianReferencePath j 0)).symm
    exact h.trans (congrArg d (gaussianReferenceHalfTurn_left j))
  have ha₁ : g (a 1) = a 1 := by
    have h : g (d (gaussianReferencePath j 1)) = d (gaussianReferenceHalfTurn (gaussianReferencePath j 1)) :=
      (ConcreteCategory.congr_hom hComm (gaussianReferencePath j 1)).symm
    exact h.trans (congrArg d (gaussianReferenceHalfTurn_right j))
  have hl₀ : g (l 0) = l 0 := by
    have h : (affineTimePath 1 0) 0 = (1 : TopCat.I) := by
      apply ULift.ext
      apply Subtype.ext
      rw [reverseParameter]
      norm_num
    change g (gaussianReferencePath i ((affineTimePath 1 0) 0)) =
      gaussianReferencePath i ((affineTimePath 1 0) 0)
    rw [h]
    exact hg.symm ▸ gaussianReferenceHalfTurn_right i
  have hl₁ : g (l 1) = l 1 := by
    have h : (affineTimePath 1 0) 1 = (0 : TopCat.I) := by
      apply ULift.ext
      apply Subtype.ext
      rw [reverseParameter]
      norm_num
    change g (gaussianReferencePath i ((affineTimePath 1 0) 1)) =
      gaussianReferencePath i ((affineTimePath 1 0) 1)
    rw [h]
    exact hg.symm ▸ gaussianReferenceHalfTurn_left i
  have hRight : p m+(1 : ℝ) = p (gaussianReferenceRight j) := by
    rw [hm,Complex.ofReal_one]
    exact (gaussianReferenceBranch_right j).symm
  have hLeft : p m+(-1 : ℝ) = p (gaussianReferenceLeft i) := by
    refine (congrArg (· + ((-1 : ℝ) : ℂ)) (gaussianReferenceBranch_right i)).trans
      (Eq.trans ?_ (gaussianReferenceBranch_left i).symm)
    rw [Complex.ofReal_neg,Complex.ofReal_one]
    ring
  have h := compactGaussian_adjacent_halfTurn_pairing_sq p hp m
    (gaussianReferenceRight j) (gaussianReferenceLeft i) 1 (-1)
    (by norm_num) (by norm_num) hRight hLeft a l ha hl ha₀ ha₁ hl₀ hl₁
  have hPush := periodEdgeDifference_pushforward (K := ℚ) (gaussianReferencePath j)
    gaussianReferenceHalfTurn g d hComm (gaussianReferenceHalfTurn_left j)
    (gaussianReferenceHalfTurn_right j) ha₀ ha₁
  have hRev : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l g hl₀ hl₁) = -u i := by
    have hC : l ≫ g = affineTimePath 1 0 ≫ (gaussianReferencePath i ≫ gaussianReferenceHalfTurn) := by
      exact (Category.assoc _ _ _).trans (congrArg (fun k => affineTimePath 1 0 ≫ (gaussianReferencePath i ≫ k)) hg)
    let c := affineTimePath 1 0 ≫ (gaussianReferencePath i ≫ gaussianReferenceHalfTurn)
    have h0 : c 0 = l 0 := (congrArg (fun f => f 0) hC).symm.trans hl₀
    have h1 : c 1 = l 1 := (congrArg (fun f => f 1) hC).symm.trans hl₁
    have hEq : periodEdgeDifference (R := ℚ) l g hl₀ hl₁ = periodPathsDifference (R := ℚ) l c h0 h1 := by
      apply Subtype.ext
      change periodEdge (R := ℚ) (l ≫ g) - periodEdge (R := ℚ) l =
        periodEdge (R := ℚ) c - periodEdge (R := ℚ) l
      rw [hC]
    rw [hEq]
    exact periodPathsDifference_affineReverse (gaussianReferencePath i)
      (gaussianReferencePath i ≫ gaussianReferenceHalfTurn) (gaussianReferenceHalfTurn_left i)
      (gaussianReferenceHalfTurn_right i) h0 h1
  change (compactPeriodCurveIntersectionForm b p hp
    (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a g ha₀ ha₁))
    (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l g hl₀ hl₁)))^2 = _ at h
  rw [← hPush,hRev,map_neg,neg_sq] at h
  exact h

#print axioms gaussianReferenceAdjacentDeck_pairing_sq

end

end MumfordUpstream.CyclicPeriodCompactCurve
