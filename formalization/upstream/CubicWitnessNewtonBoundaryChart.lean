import MumfordUpstream.CubicWitnessCommonReducedBoundary
import MumfordUpstream.CubicWitnessNewtonChartEquations
import Mumford.CubicLogNumeratorFlat

/-! The reduced exceptional divisor and its logarithmic numerator
modules on the actual affine Newton comparison charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev P := MvPolynomial (Fin 5) ℂ

private theorem specQuotient_ker_radical {A : Type} [CommRing A] (I : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.radical =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.radical))).ker := by
  have topKer (J : Ideal A) :
      RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom =
        J.comap (Scheme.ΓSpecIso (.of A)).hom.hom := by
    rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso (.of (A ⧸ J))).commRingCatIsoToRingEquiv,
      RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
      ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality]
    change RingHom.ker ((Ideal.Quotient.mk J).comp (Scheme.ΓSpecIso (.of A)).hom.hom) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  change (RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop.hom).radical =
    RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.radical))).appTop.hom
  rw [topKer, topKer, Ideal.comap_radical]

/-- The reduced exceptional divisor on this affine chart is cut out
by the product of its exceptional coordinates. -/
theorem newtonExceptionalIdeal_polynomialChart (k : Fin 29) :
    newtonExceptionalIdeal.comap (witnessNewtonPolynomialChart k) =
      (hypersurfaceInAmbient (chartExceptionalEquation k)).ker := by
  let f := witnessNewtonPolynomialChart k
  let : IsLocallyNoetherian ambientNewtonSpace :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of NewtonAmbientRing)))
  let : IsLocallyNoetherian witnessNewtonScheme := LocallyOfFiniteType.isLocallyNoetherian witnessNewtonToAmbient
  change (newtonCenterIdeal.comap witnessNewtonToAmbient).radical.comap f = _
  rw [← idealSheaf_radical_comap_of_etale f, ← Scheme.IdealSheafData.comap_comp]
  rw [show f ≫ witnessNewtonToAmbient = Spec.map (CommRingCat.ofHom (chartToNewtonBaseRing k)) from
    witnessNewtonPolynomialChart_toAmbient k]
  let : Algebra NewtonAmbientRing P := (chartToNewtonBaseRing k).toAlgebra
  change ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ampleMonomialIdeal))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap NewtonAmbientRing P)))).radical = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, specQuotient_ker_radical]
  have hRad : (ampleMonomialIdeal.map (algebraMap NewtonAmbientRing P)).radical =
      Ideal.span {chartExceptionalEquation k} := newtonChart_reducedAmpleCenter_eq k
  rw [hRad]
  rfl

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

/-- On an affine neighbourhood in a common comparison chart, the
compact reduced boundary is cut out by the pulled back Newton equation. -/
theorem compactExceptionalIdeal_commonPolynomialChart {Y : Scheme.{0}}
    (a : Y ⟶ (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel)
    (b : Y ⟶ witnessNewtonScheme)
    (hE : (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b)
    (k : Fin 29) {S : CommRingCat.{0}} (e : Spec S ⟶ Y) (v : CommRingCat.of P ⟶ S)
    (he : e ≫ b = Spec.map v ≫ witnessNewtonPolynomialChart k) :
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap (e ≫ a) =
      (hypersurfaceInAmbient (v.hom (chartExceptionalEquation k))).ker := by
  rw [Scheme.IdealSheafData.comap_comp, hE, ← Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, newtonExceptionalIdeal_polynomialChart]
  let : Algebra P S := v.hom.toAlgebra
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {chartExceptionalEquation k})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap P S))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
  rfl

/-- The intrinsic logarithmic numerators for this equation are the
flat base change of the polynomial chart module. -/
theorem newtonBoundaryNumerator_etaleBaseChange (k : Fin 29) {S : CommRingCat.{0}}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) (q : ℕ) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    letI : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsBaseChange S (logNumeratorRestriction (K := ℂ) (B := S) q (chartExceptionalEquation k)) := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra.Etale P S := ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := v)).mp hv).toAlgebra
  exact logNumeratorRestriction_isBaseChange (K := ℂ) (B := S) q (chartExceptionalEquation k)

#print axioms newtonExceptionalIdeal_polynomialChart
#print axioms compactExceptionalIdeal_commonPolynomialChart
#print axioms newtonBoundaryNumerator_etaleBaseChange

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
