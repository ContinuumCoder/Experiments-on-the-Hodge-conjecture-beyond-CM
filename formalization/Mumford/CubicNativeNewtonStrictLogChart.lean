import Mumford.CubicNativeNewtonStrictLogCoefficient
import Mumford.CubicNewtonStrictToRelaxedCoefficients

/-! The coefficient differential on an actual maximal Newton chart
is the native differential on strict logarithmic forms. -/

namespace Mumford.Cubic.Toric

open MvPolynomial KaehlerDifferential
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev polynomialFrame := etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P)

private theorem nativeLaurentTorusAlgEquiv_map_chart (a : Fin 29)
    (x : NewtonFaceRing (maximalFace a)) :
    nativeLaurentTorusAlgEquiv a (rayRingToLaurent (maximalFace a) x) =
      algebraMap P (NewtonChartTorus a) (actualNewtonChartPolynomialEquiv a x) := by
  let c := AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalFaceCharacterEquiv a)
  have h := nativeLaurentTorusEquiv_chartInclusion a (c x)
  change nativeLaurentTorusEquiv a (rayRingToLaurent (maximalFace a) x) = _
  refine Eq.trans ?_ h
  apply congrArg (nativeLaurentTorusEquiv a)
  let inc : faceMonoid a Finset.univ →+ LatticeCharacter :=
    { toFun u := u.val, map_zero' := rfl, map_add' _ _ := rfl }
  change (rayRingToLaurent (maximalFace a)) x =
    ((AddMonoidAlgebra.mapDomainRingHom ℂ inc).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ (maximalFaceCharacterEquiv a).toAddMonoidHom)) x
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

theorem nativeLaurentTorusAlgEquiv_strictEquation_factor
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) :
    let F := normalizedLocalPolynomial κ δ f + G
    nativeLaurentTorusAlgEquiv a (ambientToLaurent (rename variableIndex F)) =
      nativeLaurentTorusAlgEquiv a (AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1) *
        algebraMap P (NewtonChartTorus a) (strictPolynomial a F) := by
  intro F
  have h := faceStrictEquation_factor κ δ f hκ ht G hG a (maximalFace a) le_rfl
  let L := rayRingToLaurent (maximalFace a)
  have h₀ : L (ambientRingToFace (maximalFace a) (rename variableIndex F)) =
      ambientToLaurent (rename variableIndex F) := DFunLike.congr_fun (ambientToLaurent_factor (maximalFace a)) _
  have hStrict : L (faceStrictEquation a F (maximalFace a) le_rfl) =
      L ((actualNewtonChartPolynomialEquiv a).symm (strictPolynomial a F)) :=
    DFunLike.congr_fun (rayRingToLaurent_restrict (le_rfl : maximalFace a ≤ maximalFace a)) _
  rw [← h₀, h, map_mul, map_mul, hStrict,
    nativeLaurentTorusAlgEquiv_map_chart a ((actualNewtonChartPolynomialEquiv a).symm (strictPolynomial a F))]
  change nativeLaurentTorusAlgEquiv a (L (faceHeightMonomial a rayMinimum (maximalFace a) le_rfl)) *
      algebraMap P (NewtonChartTorus a)
        (actualNewtonChartPolynomialEquiv a ((actualNewtonChartPolynomialEquiv a).symm (strictPolynomial a F))) = _
  rw [RingEquiv.apply_symm_apply]
  congr 2
  change AddMonoidAlgebra.mapDomain (fun u : rayCharacterMonoid (maximalFace a) => u.val)
      (AddMonoidAlgebra.single (faceHeightExponent a rayMinimum (maximalFace a) le_rfl) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 2
  simp [shiftedPoleCharacter, faceHeightExponent]

/-- The normalized strict equation is regular on every maximal chart. -/
theorem normalizedStrictEquation_isRegular
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) : IsRegular (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) := by
  refine isRegular_iff_ne_zero.mpr ?_
  intro hz
  have h := nativeLaurentTorusAlgEquiv_strictEquation_factor κ δ f hκ ht G hG a
  dsimp only at h
  rw [hz, map_zero, mul_zero, ← map_zero (nativeLaurentTorusAlgEquiv a)] at h
  have hR : rename variableIndex (normalizedLocalPolynomial κ δ f + G) = 0 :=
    ambientToLaurent_injective (by
      rw [map_zero]
      exact (nativeLaurentTorusAlgEquiv a).injective h)
  have hF : normalizedLocalPolynomial κ δ f + G = 0 :=
    (MvPolynomial.rename_injective variableIndex variableIndex.injective) (by simpa only [map_zero] using hR)
  have hc := congrArg (fun F : MvPolynomial NewtonVariable ℂ => F.coeff cubicVertex) hF
  rw [normalized_with_remainder_cubic_coefficient κ δ f G hG] at hc
  exact hκ (by simpa using hc)

/-- Both coefficient rows on the corrected maximal Newton charts
use the actual exterior differential of the strict logarithmic form. -/
theorem strictNewtonChart_nativeDerivative_coefficient
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) :
    let F := normalizedLocalPolynomial κ δ f + G
    let g := strictPolynomial a F
    let t := localExceptionalEquation a
    let h := actualStrictEquation_crossingRegular κ δ f hκ ht G hG a
    let hg : IsRegular g := normalizedStrictEquation_isRegular κ δ f hκ ht G hG a
    let ht₀ : IsRegular t :=
      isRegular_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _))
    ∀ w : logNumeratorLattice (K := ℂ) 4 (g*t),
      let Z (k : Fin 5) := faceCoefficientExpansion (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1)
        (maximalFace a) (strictFourToUnsignedRelaxedSections a g h.1 h.2 w k)
      let Y := faceCoefficientExpansion (shiftedPoleHeight (zeroPoleHeight 5) 1) (maximalFace a)
        (strictFiveToSimpleTopSection a g h.1 h.2 (nativeLogDifferential polynomialFrame 4 (g*t) (hg.mul ht₀) w))
      let P₀ := ambientToLaurent (rename variableIndex F)
      relaxedPoleDifferentialCoefficient P₀ Z = P₀ * Y := by
  intro F g t h hg ht₀ w Z Y P₀
  let e := nativeLaurentTorusAlgEquiv a
  let u := boundaryTorusUnit a (chartBoundaryIndices a)
  let m := e (AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1)
  exact nativeLogDifferential_relaxedLaurentCoefficient e polynomialFrame g t hg ht₀ h.1 h.2 w
    u (boundaryTorusUnit_val a _) m P₀ Z Y
    (nativeLaurentTorusAlgEquiv_strictEquation_factor κ δ f hκ ht G hG a)
    (strictFourToUnsignedRelaxedSections_torusForm a g h.1 h.2 w)
    (strictFiveToSimpleTopSection_torusForm a g h.1 h.2 (nativeLogDifferential polynomialFrame 4 (g*t) (hg.mul ht₀) w))

#print axioms nativeLaurentTorusAlgEquiv_strictEquation_factor
#print axioms normalizedStrictEquation_isRegular
#print axioms strictNewtonChart_nativeDerivative_coefficient

end
end Mumford.Cubic.Toric
