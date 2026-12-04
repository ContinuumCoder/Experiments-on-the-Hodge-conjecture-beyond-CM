import Mumford.CubicToricGlobalCoefficientSections
import Mumford.CubicToricZeroPoleDifferential
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The differential on the Newton modification, expressed in the
ordinary polynomial coordinates of its affine base. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem ambientToLaurent_monomial (d : Fin 5 →₀ ℕ) (c : ℂ) :
    ambientToLaurent (monomial d c) = AddMonoidAlgebra.single (integerCharacterOfExponents d) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem volumeMonomial_eq_fourMonomial_mul_X (k : Fin 5) :
    ambientCharacterMonomial (ordinaryCoefficientBound 5) =
      ambientCharacterMonomial (ordinaryCoefficientBound (fourHeightIndex k)) * X k := by
  classical
  have hn (j : Fin 6) (i : Fin 5) : 0 ≤ ordinaryCoefficientBound j i := by
    unfold ordinaryCoefficientBound
    split <;> omega
  apply ambientToLaurent_injective
  rw [map_mul, ambientToLaurent_characterMonomial _ (hn _),
    ambientToLaurent_characterMonomial _ (hn _), MvPolynomial.X, ambientToLaurent_monomial,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  change ordinaryCoefficientBound 5 i =
    ordinaryCoefficientBound (fourHeightIndex k) i + (((Finsupp.single k 1 : Fin 5 →₀ ℕ) i) : ℤ)
  have hi : i.val ≠ 5 := by omega
  by_cases h : i = k
  · subst i
    simp [ordinaryCoefficientBound,fourHeightIndex,hi]
  · have hki : k ≠ i := Ne.symm h
    have hv : i.val ≠ k.val := fun he => h (Fin.ext he)
    simp [ordinaryCoefficientBound,fourHeightIndex,hi,hki,hv,Finsupp.single_apply]

/-- Conversion from the logarithmic Euler derivative to the ordinary
partial derivative in an oriented four-wedge. -/
theorem differentiateCoefficient_ordinary (k : Fin 5) (P : NewtonAmbientRing) :
    differentiateCoefficient k
      (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound (fourHeightIndex k)) * P)).coeff =
      (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound 5) *
        (C ((-1 : ℂ) ^ k.val) * pderiv k P))).coeff := by
  classical
  let B := ordinaryCoefficientBound (fourHeightIndex k)
  let F := ambientCharacterMonomial B
  let c : ℂ := (-1 : ℂ) ^ k.val
  have hF : ambientToLaurent F = AddMonoidAlgebra.single B 1 := by
    apply ambientToLaurent_characterMonomial
    intro i
    dsimp only [B,ordinaryCoefficientBound]
    split <;> omega
  have hB : B k = 0 := by simp [B,ordinaryCoefficientBound,fourHeightIndex]
  have hVol := volumeMonomial_eq_fourMonomial_mul_X k
  change ambientCharacterMonomial (ordinaryCoefficientBound 5) = F * X k at hVol
  rw [hVol]
  change differentiateCoefficient k (ambientToLaurent (F * P)).coeff =
    (ambientToLaurent ((F * X k) * (C c * pderiv k P))).coeff
  rw [show (F * X k) * (C c * pderiv k P) = F * (C c * (X k * pderiv k P)) by ac_rfl]
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add,mul_add,AddMonoidAlgebra.coeff_add] at hP hQ ⊢
    rw [hP,hQ]
  | monomial d a =>
    rw [X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ, smul_monomial, smul_eq_mul,
      C_mul_monomial]
    simp only [map_mul,hF,ambientToLaurent_monomial,AddMonoidAlgebra.single_mul_single,one_mul]
    ext u
    rw [differentiateCoefficient_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    change (c * (u k : ℂ)) * Finsupp.single (B + integerCharacterOfExponents d) a u =
      Finsupp.single (B + integerCharacterOfExponents d) (c * ((d k : ℂ) * a)) u
    by_cases hu : u = B + integerCharacterOfExponents d
    · subst u
      have hk : (B + integerCharacterOfExponents d) k = (d k : ℤ) := by
        change B k + (d k : ℤ) = (d k : ℤ)
        rw [hB,zero_add]
      simp only [Finsupp.single_eq_same,hk,Int.cast_natCast]
      exact mul_assoc _ _ _
    · simp [Finsupp.single_apply,hu,Ne.symm hu]

/-- The sheaf differential on every Newton chart agrees with the
oriented ordinary partial derivative after gluing polynomial sections. -/
theorem differentiatePolynomialSection_restrict (k : Fin 5) (P : NewtonAmbientRing)
    (a : Fin 29) :
    differentiateCoefficientSection k (maximalFace a)
      ((zeroPoleCoefficient (fourHeightIndex k)).presheaf.map (homOfLE le_top).op
        (zeroPoleSectionOfPolynomialAddEquiv (fourHeightIndex k) P)) =
    (zeroPoleCoefficient 5).presheaf.map (homOfLE le_top).op
      (zeroPoleSectionOfPolynomialAddEquiv 5 (C ((-1 : ℂ) ^ k.val) * pderiv k P)) := by
  apply RayHeight.toricCoefficientSectionExpansion_injective _ (maximalFace a)
  rw [differentiateCoefficientSection_expansion, zeroPoleSectionOfPolynomialAddEquiv_expansion,
    zeroPoleSectionOfPolynomialAddEquiv_expansion]
  exact differentiateCoefficient_ordinary k P

#print axioms differentiateCoefficient_ordinary
#print axioms differentiatePolynomialSection_restrict

end
end Mumford.Cubic.Toric
