import MumfordUpstream.AffinePolynomialLineChart
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Analysis.Complex.Basic

/-! A smooth affine chart over a principal line has étale coordinates with the parameter first. -/

namespace MumfordUpstream

open MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (d : Polynomial ℂ) {A : Type} [CommRing A] [Algebra (Localization.Away d) A]
  [Algebra.Smooth (Localization.Away d) A]

private abbrev L := Localization.Away d

/-- At a smooth affine point, retain the parameter as a distinguished
coordinate after a principal restriction. -/
theorem exists_smoothAffineLineCoordinates (z : A →+* ℂ) :
    ∃ r : A, z r ≠ 0 ∧ ∃ (n : ℕ)
      (v : MvPolynomial (Fin n ⊕ Unit) ℂ →+* Localization.Away r),
      v.Etale ∧
      (∀ c : ℂ, v (C c) = (algebraMap A (Localization.Away r)) ((algebraMap (L d) A) (algebraMap ℂ (L d) c))) ∧
      v (X (.inr ())) = (algebraMap A (Localization.Away r))
        ((algebraMap (L d) A) (algebraMap (Polynomial ℂ) (L d) Polynomial.X)) := by
  let p := RingHom.ker z
  let : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r,hr,n,hAlg,hTower,hEt⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := L d) (p := p)
  let B := Localization.Away r
  let : Algebra (MvPolynomial (Fin n) (L d)) B := hAlg
  let : IsScalarTower (L d) (MvPolynomial (Fin n) (L d)) B := hTower
  let : Algebra.IsStandardEtale (MvPolynomial (Fin n) (L d)) B := hEt
  let v₀ := algebraMap (MvPolynomial (Fin n) (L d)) B
  let v := v₀.comp (polynomialLineCoordinateMap (Fin n) d)
  have h₀ : v₀.Etale := RingHom.etale_algebraMap.mpr inferInstance
  have h : v.Etale := RingHom.Etale.stableUnderComposition _ _ (polynomialLineCoordinateMap_etale _ _) h₀
  have hC (c : L d) : v₀ (C c) = (algebraMap A B) ((algebraMap (L d) A) c) := by
    change algebraMap (MvPolynomial (Fin n) (L d)) B (algebraMap (L d) (MvPolynomial (Fin n) (L d)) c) = _
    rw [← IsScalarTower.algebraMap_apply (L d) (MvPolynomial (Fin n) (L d)) B,
      IsScalarTower.algebraMap_apply (L d) A B]
  refine ⟨r,hr,n,v,h,?_,?_⟩
  · intro c
    exact (congrArg v₀ (polynomialLineCoordinateMap_C _ d c)).trans (hC _)
  · exact (congrArg v₀ (polynomialLineCoordinateMap_X_parameter _ d)).trans (hC _)

#print axioms exists_smoothAffineLineCoordinates

end
end MumfordUpstream
