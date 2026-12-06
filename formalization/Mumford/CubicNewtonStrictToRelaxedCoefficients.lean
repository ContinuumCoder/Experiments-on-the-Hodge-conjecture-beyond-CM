import Mumford.CubicNativeLogToRelaxed
import Mumford.CubicNewtonBoundaryNumerator
import Mumford.CubicNewtonRelaxedSectionShift
import Mumford.CubicPolynomialCrossingRegular
import Mumford.CubicNativeNewtonCommonRestriction
import Mumford.CubicNativeCoefficientDifferential

/-! The intrinsic strict logarithmic numerators give actual sections
of the relaxed coefficient modules on a maximal Newton chart. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private abbrev P := MvPolynomial (Fin 5) ℂ

abbrev localExceptionalEquation (a : Fin 29) : P :=
  etalePolynomialBoundaryProduct (K := ℂ) (A := P) (chartBoundaryIndices a)

theorem localExceptionalEquation_eq (a : Fin 29) : localExceptionalEquation a = chartExceptionalEquation a := rfl

private abbrev polynomialFrame := etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P)

def strictFourClearedBoundarySections (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a)) :
    faceFourCoefficientSections (maximalFace a) := by
  let v := strictLogToRelaxed polynomialFrame 4 g (localExceptionalEquation a) hT hG 0 w
  let ω := normalizedBoundaryNumerator a (chartBoundaryIndices a) 4 v.val
  exact (fourCoefficientSectionEquivLog a).symm ⟨ω,normalizedBoundaryFour_mem_mixed a _ v⟩

private def strictFiveClearedBoundarySectionAt (s : ℕ) (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a)) :
    faceTopCoefficientSections (maximalFace a) := by
  let v := strictLogToRelaxed polynomialFrame 5 g (localExceptionalEquation a) hT hG s w
  let ω := normalizedBoundaryNumerator a (chartBoundaryIndices a) 5 v.val
  exact (topCoefficientSectionEquivLog a).symm ⟨ω,normalizedBoundaryTop_mem_mixed a _ v.val⟩

def strictFiveClearedBoundarySection (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a)) :
    faceTopCoefficientSections (maximalFace a) :=
  strictFiveClearedBoundarySectionAt 1 a g hT hG w

/-- A genuine logarithmic top form gives a simple-top coefficient
section before allowing the larger double-pole range. -/
def strictFiveToSimpleTopSection (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a)) :
    Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight 5) 1),
      openFace (maximalFace a)) :=
  shiftedPoleSection (maximalFace a) a le_rfl (zeroPoleHeight 5) 1
    (strictFiveClearedBoundarySectionAt 0 a g hT hG w)

theorem strictFiveToSimpleTopSection_torusForm (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a)) :
    let e := nativeLaurentTorusAlgEquiv a
    let Z := faceCoefficientExpansion (shiftedPoleHeight (zeroPoleHeight 5) 1) (maximalFace a)
      (strictFiveToSimpleTopSection a g hT hG w)
    formsMap (CommAlgCat.ofHom e.toAlgHom) 5 (intrinsicLaurentTop Z) =
      e (AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1) •
        normalizedBoundaryNumerator a (chartBoundaryIndices a) 5 w.val := by
  dsimp only
  unfold strictFiveToSimpleTopSection
  rw [shiftedPoleSection_expansion]
  let e := nativeLaurentTorusAlgEquiv a
  let s := strictFiveClearedBoundarySectionAt 0 a g hT hG w
  let M : LaurentRing := AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1
  have hs : formsMap (CommAlgCat.ofHom e.toAlgHom) 5 (intrinsicLaurentTop (faceTopLaurent (maximalFace a) s)) =
      (topCoefficientSectionEquivLog a s).val := by
    rw [intrinsicLaurentTop_restrict]
    rfl
  have hNorm : (topCoefficientSectionEquivLog a s).val =
      normalizedBoundaryNumerator a (chartBoundaryIndices a) 5 w.val := by
    unfold s strictFiveClearedBoundarySectionAt
    rw [AddEquiv.apply_symm_apply]
    change normalizedBoundaryNumerator a (chartBoundaryIndices a) 5
      (strictLogToRelaxed polynomialFrame 5 g (localExceptionalEquation a) hT hG 0 w).val =
      normalizedBoundaryNumerator a (chartBoundaryIndices a) 5 w.val
    apply congrArg
    change (g^0) • w.val = w.val
    rw [pow_zero,one_smul]
  change formsMap (CommAlgCat.ofHom e.toAlgHom) 5 (intrinsicLaurentTop (M * faceTopLaurent (maximalFace a) s)) = _
  have hM : intrinsicLaurentTop (M * faceTopLaurent (maximalFace a) s) =
      M • intrinsicLaurentTop (faceTopLaurent (maximalFace a) s) := by
    simp only [intrinsicLaurentTop, mul_smul]
  rw [hM, formsMap_smul, hs, hNorm]
  rfl

def strictFourToRelaxedSections (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a)) :
    ∀ k : Fin 5, Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1),
      openFace (maximalFace a)) :=
  fun k => shiftedPoleSection (maximalFace a) a le_rfl (zeroPoleHeight (fourHeightIndex k)) 1
    (strictFourClearedBoundarySections a g hT hG w k)

def strictFiveToRelaxedSection (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a)) :
    Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight 5) 2),
      openFace (maximalFace a)) :=
  shiftedPoleSection (maximalFace a) a le_rfl (zeroPoleHeight 5) 2 (strictFiveClearedBoundarySection a g hT hG w)

theorem strictFourToRelaxedSections_restrict (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a))
    (S : NewtonFace) (hS : S ≤ maximalFace a) (k : Fin 5) :
    (RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1)).presheaf.map
      (homOfLE (openFace_le hS)).op (strictFourToRelaxedSections a g hT hG w k) =
      shiftedPoleSection S a hS (zeroPoleHeight (fourHeightIndex k)) 1
        (faceFourCoefficientRestriction hS (strictFourClearedBoundarySections a g hT hG w) k) :=
  shiftedPoleSection_restrict hS a le_rfl _ 1 _

/-- In the increasing-order, unsigned omitted wedge the coordinate
opposite the omitted direction is multiplied by its orientation sign. -/
def strictFourToUnsignedRelaxedSections (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a)) :
    ∀ k : Fin 5, Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1),
      openFace (maximalFace a)) :=
  fun k => (-1 : ℤ)^k.val • strictFourToRelaxedSections a g hT hG w k

theorem strictFourToUnsignedRelaxedSections_restrict (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a))
    (S : NewtonFace) (hS : S ≤ maximalFace a) (k : Fin 5) :
    (RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1)).presheaf.map
      (homOfLE (openFace_le hS)).op (strictFourToUnsignedRelaxedSections a g hT hG w k) =
      (-1 : ℤ)^k.val • shiftedPoleSection S a hS (zeroPoleHeight (fourHeightIndex k)) 1
        (faceFourCoefficientRestriction hS (strictFourClearedBoundarySections a g hT hG w) k) := by
  unfold strictFourToUnsignedRelaxedSections
  rw [map_zsmul,strictFourToRelaxedSections_restrict]

theorem strictFiveToRelaxedSection_restrict (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 5 (g * localExceptionalEquation a))
    (S : NewtonFace) (hS : S ≤ maximalFace a) :
    (RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight 5) 2)).presheaf.map
      (homOfLE (openFace_le hS)).op (strictFiveToRelaxedSection a g hT hG w) =
      shiftedPoleSection S a hS (zeroPoleHeight 5) 2
        ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le hS)).op
          (strictFiveClearedBoundarySection a g hT hG w)) :=
  shiftedPoleSection_restrict hS a le_rfl _ 2 _

private theorem intrinsicLaurentFour_injective : Function.Injective intrinsicLaurentFour := by
  intro x y h
  have h' := congrArg (formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv 0).toAlgHom) 4) h
  rw [intrinsicLaurentFour_restrict,intrinsicLaurentFour_restrict] at h'
  exact (originalLaurentFour_bijective 0).injective h'

private theorem intrinsicLaurentFour_scale (u : LaurentRing) (x : Fin 5 → LaurentRing) :
    intrinsicLaurentFour (fun k => u * x k) = u • intrinsicLaurentFour x := by
  unfold intrinsicLaurentFour
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul,mul_assoc]

/-- The unsigned components of a native logarithmic four-form recover
that very form in the ordered torus exterior frame. -/
theorem strictFourToUnsignedRelaxedSections_torusForm (a : Fin 29) (g : P)
    (hT : IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)))
    (hG : IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g * localExceptionalEquation a)) :
    let e := nativeLaurentTorusAlgEquiv a
    let Z (k : Fin 5) := faceCoefficientExpansion (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1)
      (maximalFace a) (strictFourToUnsignedRelaxedSections a g hT hG w k)
    formsMap (CommAlgCat.ofHom e.toAlgHom) 4 (coefficientLaurentFour Z) =
      e (AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1) •
        normalizedBoundaryNumerator a (chartBoundaryIndices a) 4 w.val := by
  dsimp only
  let e := nativeLaurentTorusAlgEquiv a
  let s := strictFourClearedBoundarySections a g hT hG w
  let m : LaurentRing := AddMonoidAlgebra.single (shiftedPoleCharacter a 1) 1
  let Z (k : Fin 5) := faceCoefficientExpansion (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1)
    (maximalFace a) (strictFourToUnsignedRelaxedSections a g hT hG w k)
  have hZ (k : Fin 5) : Z k = (-1 : ℤ)^k.val • (m * faceFourLaurent (maximalFace a) s k) := by
    apply AddMonoidAlgebra.coeff_injective
    change (faceCoefficientExpansion _ _ ((-1 : ℤ)^k.val • strictFourToRelaxedSections a g hT hG w k)).coeff =
      AddMonoidAlgebra.coeffAddEquiv ((-1 : ℤ)^k.val • (m * faceFourLaurent (maximalFace a) s k))
    rw [map_zsmul]
    change RayHeight.toricCoefficientSectionExpansion _ _
      ((-1 : ℤ)^k.val • strictFourToRelaxedSections a g hT hG w k) = _
    rw [map_zsmul]
    congr 1
    exact congrArg AddMonoidAlgebra.coeff
      (shiftedPoleSection_expansion (maximalFace a) a le_rfl (zeroPoleHeight (fourHeightIndex k)) 1 (s k))
  have hSign : (fun k => algebraMap ℂ LaurentRing (signOfOmission k) * Z k) =
      fun k => m * faceFourLaurent (maximalFace a) s k := by
    funext k
    rw [hZ k, zsmul_eq_mul]
    have hCast : (((-1 : ℤ)^k.val : ℤ) : LaurentRing) = algebraMap ℂ LaurentRing (signOfOmission k) := by
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, signOfOmission, map_pow, map_neg, map_one]
    rw [hCast, ← mul_assoc, ← map_mul, signOfOmission_sq, map_one, one_mul]
  have hs : formsMap (CommAlgCat.ofHom e.toAlgHom) 4
      (intrinsicLaurentFour (faceFourLaurent (maximalFace a) s)) = (fourCoefficientSectionEquivLog a s).val := by
    rw [intrinsicLaurentFour_restrict]
    rfl
  have hNorm : (fourCoefficientSectionEquivLog a s).val =
      normalizedBoundaryNumerator a (chartBoundaryIndices a) 4 w.val := by
    unfold s strictFourClearedBoundarySections
    rw [AddEquiv.apply_symm_apply]
    change normalizedBoundaryNumerator a (chartBoundaryIndices a) 4
      (strictLogToRelaxed polynomialFrame 4 g (localExceptionalEquation a) hT hG 0 w).val =
      normalizedBoundaryNumerator a (chartBoundaryIndices a) 4 w.val
    apply congrArg
    change (g^0) • w.val = w.val
    rw [pow_zero,one_smul]
  change formsMap (CommAlgCat.ofHom e.toAlgHom) 4 (coefficientLaurentFour Z) = _
  rw [coefficientLaurentFour_eq_signed, hSign, intrinsicLaurentFour_scale, formsMap_smul, hs, hNorm]
  rfl

theorem relaxedFourSection_overlap_of_nativeForms (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) (x y : faceFourCoefficientSections S)
    (h : faceFourCoefficientToCommonForm S y =
      rayRingToLaurent S (faceHeightTransition S a b ha hb rayMinimum).val • faceFourCoefficientToCommonForm S x) :
    ∀ k : Fin 5, shiftedPoleSection S b hb (zeroPoleHeight (fourHeightIndex k)) 1 (y k) =
      shiftedPoleSection S a ha (zeroPoleHeight (fourHeightIndex k)) 1 (x k) := by
  let u := rayRingToLaurent S (faceHeightTransition S a b ha hb rayMinimum).val
  change intrinsicLaurentFour (faceFourLaurent S y) = u • intrinsicLaurentFour (faceFourLaurent S x) at h
  rw [← intrinsicLaurentFour_scale] at h
  have hXY := intrinsicLaurentFour_injective h
  intro k
  apply shiftedPoleSection_overlap S a b ha hb _ 1 (x k) (y k)
  simpa only [pow_one,faceFourLaurent,u] using congrFun hXY k

theorem relaxedFiveSection_overlap_of_nativeForms (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) (x y : faceTopCoefficientSections S)
    (h : faceTopCoefficientToCommonForm S y =
      (rayRingToLaurent S (faceHeightTransition S a b ha hb rayMinimum).val)^2 •
        faceTopCoefficientToCommonForm S x) :
    shiftedPoleSection S b hb (zeroPoleHeight 5) 2 y = shiftedPoleSection S a ha (zeroPoleHeight 5) 2 x := by
  let u := (rayRingToLaurent S (faceHeightTransition S a b ha hb rayMinimum).val)^2
  change intrinsicLaurentTop (faceTopLaurent S y) = u • intrinsicLaurentTop (faceTopLaurent S x) at h
  have hScale : intrinsicLaurentTop (u * faceTopLaurent S x) = u • intrinsicLaurentTop (faceTopLaurent S x) := by
    unfold intrinsicLaurentTop
    rw [smul_smul]
  apply shiftedPoleSection_overlap S a b ha hb _ 2 x y
  exact intrinsicLaurentTop_injective (h.trans hScale.symm)

theorem actualStrictEquation_crossingRegular (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    let g := strictPolynomial a (normalizedLocalPolynomial κ δ f + G)
    IsRegular (algebraMap P (hypersurfaceRing g) (localExceptionalEquation a)) ∧
      IsRegular (algebraMap P (hypersurfaceRing (localExceptionalEquation a)) g) := by
  intro g
  refine ⟨normalizedStrictPolynomial_exceptional_regular κ δ f hκ ht G hG a,?_⟩
  apply polynomial_regular_mod_coordinateProduct
  intro i hi
  exact normalizedStrictPolynomial_not_dvd_exceptional κ δ f hκ ht G hG a i
    (Finset.mem_filter.mp hi).2

theorem shiftedPoleHeight_four (k : Fin 5) :
    shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1 = fun p => rayMinimum p + oldBoundaryOffset k p := by
  funext p
  simp [shiftedPoleHeight,zeroPoleHeight,oldBoundaryOffset,fourHeightIndex]

#print axioms strictFourToRelaxedSections
#print axioms strictFiveToRelaxedSection
#print axioms strictFiveToSimpleTopSection_torusForm
#print axioms strictFourToRelaxedSections_restrict
#print axioms strictFourToUnsignedRelaxedSections_restrict
#print axioms strictFourToUnsignedRelaxedSections_torusForm
#print axioms strictFiveToRelaxedSection_restrict
#print axioms relaxedFourSection_overlap_of_nativeForms
#print axioms relaxedFiveSection_overlap_of_nativeForms
#print axioms actualStrictEquation_crossingRegular

end
end Mumford.Cubic.Toric
