import MumfordUpstream.GaussianFamilyNormalForm
import MumfordUpstream.GaussianWeierstrassAffineOrbits

/-! The affine Weierstrass chart at a nonzero fixed parameter is
presented by the normalized quartic double cover. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

def fixedIncidenceValue {A : Type*} [CommRing A] [Algebra ℂ A] (a : Fin 4 → A) (z : ℂ) : A :=
  let t := algebraMap ℂ A z
  t ^ 3 - a 0 * t ^ 2 + a 1 * t - a 2

def fixedIncidenceBlock {A : Type*} [CommRing A] [Algebra ℂ A] (p : IncidenceIndex → ℂ)
    (a : Fin 4 → A) (block : Fin 4 → IncidenceIndex) : A :=
  ∏ j, fixedIncidenceValue a (p (block j))

theorem fixedIncidenceBlock_map {A S : Type*} [CommRing A] [CommRing S] [Algebra ℂ A] [Algebra ℂ S]
    (p : IncidenceIndex → ℂ) (a : Fin 4 → A) (block : Fin 4 → IncidenceIndex) (f : A →ₐ[ℂ] S) :
    f (fixedIncidenceBlock p a block) = fixedIncidenceBlock p (f ∘ a) block := by
  simp only [fixedIncidenceBlock,fixedIncidenceValue,map_prod,map_sub,map_add,map_mul,map_pow,
    AlgHom.commutes,Function.comp_apply]

private def fixedCoordinateBaseMap {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (c : A) (a : Fin 4 → A) : WeierstrassBase →ₐ[ℂ] A :=
  let s := a 3
  let d := fixedIncidenceBlock p a Sum.inl * s ^ 2 * (s - 1)
  MvPolynomial.aeval (Fin.lastCases (c * d) a)

abbrev weierstrassBaseFromNormalizedCoordinates {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (c : A) (a : Fin 4 → A) : WeierstrassBase →ₐ[ℂ] A :=
  fixedCoordinateBaseMap p c a

theorem weierstrassBaseFromNormalizedCoordinates_rename {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (c : A) (a : Fin 4 → A) (q : MvPolynomial (Fin 4) ℂ) :
    weierstrassBaseFromNormalizedCoordinates p c a (MvPolynomial.rename Fin.castSucc q) =
      MvPolynomial.aeval a q := by
  change MvPolynomial.aeval (Fin.lastCases _ a) (MvPolynomial.rename Fin.castSucc q) = _
  rw [MvPolynomial.aeval_rename]
  have h (b : A) : (Fin.lastCases b a : Fin 5 → A) ∘ Fin.castSucc = a := by
    apply _root_.funext
    intro i
    change Fin.lastCases b a i.castSucc = a i
    rw [Fin.lastCases_castSucc]
  rw [h]

private theorem fixedIncidenceValue_image {A : Type*} [CommRing A] [Algebra ℂ A]
    (a : Fin 4 → A) (φ : WeierstrassBase →ₐ[ℂ] A)
    (h : ∀ i : Fin 4, φ (MvPolynomial.X i.castSucc) = a i) (z : ℂ) :
    φ (incidence z) = fixedIncidenceValue a z := by
  have hc : φ (MvPolynomial.C z) = algebraMap ℂ A z := φ.commutes z
  change φ (MvPolynomial.C z ^ 3 - MvPolynomial.X (0 : Fin 4).castSucc *
    MvPolynomial.C z ^ 2 + MvPolynomial.X (1 : Fin 4).castSucc * MvPolynomial.C z -
    MvPolynomial.X (2 : Fin 4).castSucc) = _
  simp only [map_add,map_sub,map_mul,map_pow,hc,h,fixedIncidenceValue]

private theorem fixedParameterDenominator_image {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (a : Fin 4 → A) (φ : WeierstrassBase →ₐ[ℂ] A)
    (h : ∀ i : Fin 4, φ (MvPolynomial.X i.castSucc) = a i) :
    φ (firstIncidenceProduct p * MvPolynomial.X 3 ^ 2 * (MvPolynomial.X 3 - 1)) =
      fixedIncidenceBlock p a Sum.inl * (a 3)^2 * (a 3 - 1) := by
  have h3 : φ (MvPolynomial.X 3) = a 3 := h 3
  simp only [map_mul,map_pow,map_sub,map_one,h3,firstIncidenceProduct,map_prod,
    fixedIncidenceValue_image a φ h,fixedIncidenceBlock]

theorem weierstrass_base_eq_from_normalized_coordinates {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (χ : WeierstrassOpenRing p →ₐ[ℂ] A) (a : Fin 4 → A) (c : A)
    (ha : ∀ i, χ (openBase p (MvPolynomial.X i.castSucc)) = a i)
    (hc : χ (weierstrassParameterUnit p) = c) (q : WeierstrassBase) :
    χ (openBase p q) = weierstrassBaseFromNormalizedCoordinates p c a q := by
  let φ : WeierstrassBase →ₐ[ℂ] A :=
    { toRingHom := χ.toRingHom.comp (openBase p)
      commutes' := fun z => χ.commutes z }
  change φ q = fixedCoordinateBaseMap p c a q
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hd := fixedParameterDenominator_image p a φ ha
    have hh := congrArg χ (weierstrassParameterUnit_mul_denominator p)
    change χ _ = φ (MvPolynomial.X 4) at hh
    rw [map_mul,hc,show χ (openBase p _) = φ _ from rfl,hd] at hh
    rw [fixedCoordinateBaseMap,MvPolynomial.aeval_X,Fin.lastCases_last]
    exact hh.symm
  · rw [fixedCoordinateBaseMap,MvPolynomial.aeval_X,Fin.lastCases_castSucc]
    exact ha i

/-- The normalized coordinates of every point of the marked open satisfy
the quartic equation and invert the marked base factors. -/
theorem weierstrassFixedCoordinates_of_algHom {A : Type} [CommRing A] [Algebra ℂ A]
    (p : IncidenceIndex → ℂ) (f : WeierstrassOpenRing p →ₐ[ℂ] A) :
    let a : Fin 4 → A := fun i => f (openBase p (MvPolynomial.X i.castSucc))
    let c := f (weierstrassParameterUnit p)
    let P := fixedIncidenceBlock p a Sum.inl
    let Q := fixedIncidenceBlock p a Sum.inr
    IsUnit (P * Q * (a 3 * (a 3 - 1))) ∧
      f (gaussianNormalizedOrdinate p) ^ 2 = c * gaussianUntwistedRadicand c (a 3) P Q := by
  intro a c P Q
  let φ : WeierstrassBase →ₐ[ℂ] A :=
    { toRingHom := f.toRingHom.comp (openBase p)
      commutes' := fun z => f.commutes z }
  have hInc := fixedIncidenceValue_image a φ (fun _ => rfl)
  have h₁ : f (openBase p (firstIncidenceProduct p)) = P := by
    change φ (firstIncidenceProduct p) = P
    simp only [P,firstIncidenceProduct,map_prod,hInc,fixedIncidenceBlock]
  have h₂ : f (openBase p (secondIncidenceProduct p)) = Q := by
    change φ (secondIncidenceProduct p) = Q
    simp only [Q,secondIncidenceProduct,map_prod,hInc,fixedIncidenceBlock]
  have h₃ : f (openBase p (MvPolynomial.X 3)) = a 3 := rfl
  have hu := (IsLocalization.Away.algebraMap_isUnit
    (S := WeierstrassOpenRing p) (weierstrassDenominator p)).map f
  change IsUnit (φ (incidenceProduct p * (MvPolynomial.X 3 * (MvPolynomial.X 3 - 1)) *
    MvPolynomial.X 4)) at hu
  have hP : φ (firstIncidenceProduct p) = P := h₁
  have hQ : φ (secondIncidenceProduct p) = Q := h₂
  have hs : φ (MvPolynomial.X 3) = a 3 := h₃
  simp only [incidenceProduct_eq_blocks,map_mul,map_sub,map_one,hP,hQ,hs] at hu
  refine ⟨isUnit_of_mul_isUnit_left hu,?_⟩
  have he := congrArg f (gaussianNormalizedOrdinate_sq p)
  simpa only [c,map_pow,map_mul,map_sub,map_one,map_add,gaussianUntwistedRadicand,h₁,h₂,h₃] using he

/-- The normalized equation presents the marked affine chart over
arbitrary complex algebras. -/
theorem exists_weierstrassAffineMap
    {A : Type*} [CommRing A] [Algebra ℂ A] (p : IncidenceIndex → ℂ)
    (c : A) (hc : IsUnit c) (a : Fin 4 → A) (w : A)
    (hInv : IsUnit (fixedIncidenceBlock p a Sum.inl * fixedIncidenceBlock p a Sum.inr * (a 3 * (a 3 - 1))))
    (hEq : w ^ 2 = c * gaussianUntwistedRadicand c (a 3)
      (fixedIncidenceBlock p a Sum.inl) (fixedIncidenceBlock p a Sum.inr)) :
    ∃! χ : WeierstrassOpenRing p →ₐ[ℂ] A,
      (∀ i : Fin 4, χ (openBase p (MvPolynomial.X i.castSucc)) = a i) ∧
      χ (weierstrassParameterUnit p) = c ∧ χ (gaussianNormalizedOrdinate p) = w := by
  let P := fixedIncidenceBlock p a Sum.inl
  let Q := fixedIncidenceBlock p a Sum.inr
  let s := a 3
  let d := P * s ^ 2 * (s - 1)
  let c₀ := c
  have hP : IsUnit P := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hInv)
  have hs : IsUnit s := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hInv)
  have hs' : IsUnit (s-1) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hInv)
  have hd : IsUnit d := (hP.mul (hs.pow 2)).mul hs'
  have hc₀ : IsUnit c₀ := hc
  let φ := fixedCoordinateBaseMap p c a
  have hVar (i : Fin 4) : φ (MvPolynomial.X i.castSucc) = a i := by
    simp [φ,fixedCoordinateBaseMap]
  have hX : φ (MvPolynomial.X 4) = c₀ * d := by
    simp only [φ,fixedCoordinateBaseMap,MvPolynomial.aeval_X]
    change Fin.lastCases (c₀*d) a (Fin.last 4) = c₀*d
    exact Fin.lastCases_last
  have hInc := fixedIncidenceValue_image a φ hVar
  have hBlocks : φ (incidenceProduct p) = P * Q := by
    rw [incidenceProduct_eq_blocks]
    simp [firstIncidenceProduct,secondIncidenceProduct, fixedIncidenceBlock, P,Q,hInc]
  have hS : φ (MvPolynomial.X 3) = s := hVar 3
  have hD : φ (firstIncidenceProduct p * MvPolynomial.X 3 ^ 2 * (MvPolynomial.X 3 - 1)) = d := by
    exact fixedParameterDenominator_image p a φ hVar
  have he : (weierstrassEquation p).eval₂ φ.toRingHom (w*d) = 0 := by
    simp only [weierstrassEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    change (w*d)^2 = φ (MvPolynomial.X 4 ^ 3 +
      (incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)) * MvPolynomial.X 4)
    simp only [map_add,map_mul,map_pow,map_sub,map_one,hX,hBlocks,hS]
    rw [mul_pow,hEq]
    unfold gaussianUntwistedRadicand
    change c₀ * (s * (s - 1) * (c₀^2 * P * s + Q * (s - 1))) * d^2 = _
    dsimp only [d]
    ring
  let ψ : WeierstrassRing p →ₐ[ℂ] A := AdjoinRoot.liftAlgHom (weierstrassEquation p) φ (w*d) he
  have hψ (z : WeierstrassBase) : ψ (AdjoinRoot.of (weierstrassEquation p) z) = φ z :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hUnit : IsUnit (ψ (weierstrassDenominator p)) := by
    change IsUnit (ψ (AdjoinRoot.of (weierstrassEquation p)
      (incidenceProduct p * (MvPolynomial.X 3 * (MvPolynomial.X 3 - 1)) * MvPolynomial.X 4)))
    rw [hψ,map_mul,map_mul,map_mul,map_sub,map_one,hS,hBlocks,hX]
    exact hInv.mul (hc₀.mul hd)
  let χ : WeierstrassOpenRing p →ₐ[ℂ] A :=
    IsLocalization.Away.liftAlgHom (weierstrassDenominator p) hUnit
  have hχ₀ (z : WeierstrassRing p) : χ (algebraMap (WeierstrassRing p) _ z) = ψ z := by
    dsimp only [χ]
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hχ (z : WeierstrassBase) : χ (openBase p z) = φ z :=
    (hχ₀ _).trans (hψ z)
  have hXχ : χ (openBase p (MvPolynomial.X 4)) = c₀*d := (hχ _).trans hX
  have hdχ : χ (gaussianOrdinateDenominator p) = d := by
    rw [gaussianOrdinateDenominator_val,hχ,hD]
  have hcχ : χ (weierstrassParameterUnit p) = c₀ := by
    have h := congrArg χ (weierstrassParameterUnit_mul_denominator p)
    rw [map_mul, hχ, hD, hXχ] at h
    exact hd.mul_right_cancel h
  have hyχ : χ (openRoot p) = w*d := by
    change χ (algebraMap (WeierstrassRing p) _ (AdjoinRoot.root (weierstrassEquation p))) = _
    rw [hχ₀]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hwχ : χ (gaussianNormalizedOrdinate p) = w := by
    let D := gaussianOrdinateDenominator p
    have hDen : χ (↑D⁻¹ : WeierstrassOpenRing p) * d = 1 := by
      rw [← hdχ, ← map_mul, D.inv_mul, map_one]
    change χ (openRoot p * (↑D⁻¹ : WeierstrassOpenRing p)) = w
    rw [map_mul,hyχ,mul_assoc,mul_comm d,hDen,mul_one]
  refine ⟨χ,⟨fun i => (hχ _).trans (hVar i), hcχ, hwχ⟩,?_⟩
  intro ρ hρ
  let ρ₀ : WeierstrassBase →ₐ[ℂ] A :=
    { toRingHom := ρ.toRingHom.comp (openBase p)
      commutes' := fun z => ρ.commutes z }
  have hden' : ρ (openBase p (firstIncidenceProduct p * MvPolynomial.X 3 ^ 2 *
      (MvPolynomial.X 3 - 1))) = d :=
    fixedParameterDenominator_image p a ρ₀ hρ.1
  have hρX : ρ (openBase p (MvPolynomial.X 4)) = c₀*d := by
    have h := congrArg ρ (weierstrassParameterUnit_mul_denominator p)
    change ρ _ = ρ (openBase p (MvPolynomial.X 4)) at h
    rw [map_mul,hρ.2.1,hden'] at h
    exact h.symm
  have hBase : ρ.toRingHom.comp (openBase p) = χ.toRingHom.comp (openBase p) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change ρ (openBase p (MvPolynomial.C z)) = χ (openBase p (MvPolynomial.C z))
      change ρ (algebraMap ℂ (WeierstrassOpenRing p) z) = χ (algebraMap ℂ (WeierstrassOpenRing p) z)
      rw [ρ.commutes, χ.commutes]
    · intro j
      change ρ (openBase p (MvPolynomial.X j)) = χ (openBase p (MvPolynomial.X j))
      refine Fin.lastCases (hρX.trans hXχ.symm) (fun i => ?_) j
      · exact (hρ.1 i).trans ((hχ _).trans (hVar i)).symm
  apply targetCharacter_ext p
  · intro i
    exact DFunLike.congr_fun hBase (MvPolynomial.X i)
  · let D := gaussianOrdinateDenominator p
    have hDρ : ρ (D : WeierstrassOpenRing p) = d := by
      dsimp only [D]
      rw [gaussianOrdinateDenominator_val]
      exact hden'
    have hNorm : gaussianNormalizedOrdinate p * (D : WeierstrassOpenRing p) = openRoot p := by
      change (openRoot p * (↑D⁻¹ : WeierstrassOpenRing p)) * (D : WeierstrassOpenRing p) = _
      rw [mul_assoc,D.inv_mul,mul_one]
    have hh := congrArg ρ hNorm
    rw [map_mul,hρ.2.2,hDρ] at hh
    exact hh.symm.trans hyχ.symm

/-- The specialization of the normalized presentation at a nonzero
constant parameter. -/
theorem exists_weierstrassFixedAffineMap
    {A : Type*} [CommRing A] [Algebra ℂ A] (p : IncidenceIndex → ℂ)
    (c : ℂ) (hc : c ≠ 0) (a : Fin 4 → A) (w : A)
    (hInv : IsUnit (fixedIncidenceBlock p a Sum.inl * fixedIncidenceBlock p a Sum.inr * (a 3 * (a 3 - 1))))
    (hEq : w ^ 2 = algebraMap ℂ A c * gaussianUntwistedRadicand (algebraMap ℂ A c) (a 3)
      (fixedIncidenceBlock p a Sum.inl) (fixedIncidenceBlock p a Sum.inr)) :
    ∃! χ : WeierstrassOpenRing p →ₐ[ℂ] A,
      (∀ i : Fin 4, χ (openBase p (MvPolynomial.X i.castSucc)) = a i) ∧
      χ (weierstrassParameterUnit p) = algebraMap ℂ A c ∧ χ (gaussianNormalizedOrdinate p) = w :=
  exists_weierstrassAffineMap p (algebraMap ℂ A c) ((isUnit_iff_ne_zero.mpr hc).map _) a w hInv hEq

#print axioms exists_weierstrassAffineMap
#print axioms exists_weierstrassFixedAffineMap
#print axioms weierstrassFixedCoordinates_of_algHom

end
end MumfordUpstream.GaussianWeierstrassScheme
