import MumfordUpstream.GaussianAuxiliaryAffinePoints
import MumfordUpstream.GaussianEllipticRotationDifferential
import MumfordUpstream.GaussianQuarticAffineRotation

/-! Ordinary point formulas for the two compact Gaussian elliptic rotations. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem map_finitePointInclusion (b : AuxiliaryCurve)
    (s : compactOver b ⟶ compactOver b) (f : AffineRing b →ₐ[ℂ] AffineRing b)
    (h : (compactFiniteChartOver b).left ≫ s.left =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (compactFiniteChartOver b).left)
    (χ : affineComplexPoints (AffineRing b)) :
    schemeComplexPoints.map s (finitePointInclusion b (affinePointHomeomorph b χ)) =
      finitePointInclusion b (affinePointHomeomorph b (χ.comp f)) := by
  have hc (η : affineComplexPoints (AffineRing b)) :
      finitePointInclusion b (affinePointHomeomorph b η) =
        schemeComplexPoints.map (compactFiniteChartOver b) (affineSchemePointEquiv _ η) := by
    unfold finitePointInclusion finiteSchemePointHomeomorph
    simp
    rfl
  rw [hc,hc]
  let u := affineAlgHomOverSpecEquiv ℂ (AffineRing b) (AffineRing b) f
  have hu : compactFiniteChartOver b ≫ s = u ≫ compactFiniteChartOver b :=
    Over.OverMorphism.ext h
  change ((affineSchemePointEquiv _ χ ≫ compactFiniteChartOver b) ≫ s) = _
  rw [Category.assoc,hu,← Category.assoc,← affineSchemePointEquiv_comap]
  rfl

private theorem ellipticAffineRotation_coordinates (χ : affineComplexPoints (AffineRing .E₀)) :
    (affinePointHomeomorph .E₀ (χ.comp ellipticAffineRotation)).val =
      (-(affinePointHomeomorph .E₀ χ).val.1, -Complex.I * (affinePointHomeomorph .E₀ χ).val.2) := by
  change (χ (ellipticAffineRotation ellipticAffineX), χ (ellipticAffineRotation ellipticAffineY)) =
    (-χ ellipticAffineX, -Complex.I * χ ellipticAffineY)
  simp only [ellipticAffineRotation_x,ellipticAffineRotation_y,map_neg,map_mul,AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

private theorem gaussianQuarticAffineRotation_coordinates (χ : affineComplexPoints (AffineRing .E_g)) :
    (affinePointHomeomorph .E_g (χ.comp (gaussianQuarticAffineRotation.restrictScalars ℂ))).val =
      ((affinePointHomeomorph .E_g χ).val.1, -Complex.I * (affinePointHomeomorph .E_g χ).val.2) := by
  change (χ (gaussianQuarticAffineRotation (finiteParameterCoordinate .E_g)),
    χ (gaussianQuarticAffineRotation (finiteRootCoordinate .E_g))) =
    (χ (finiteParameterCoordinate .E_g), -Complex.I * χ (finiteRootCoordinate .E_g))
  have hx : gaussianQuarticAffineRotation (finiteParameterCoordinate .E_g) = finiteParameterCoordinate .E_g :=
    gaussianQuarticAffineRotation.commutes X
  rw [hx,gaussianQuarticAffineRotation_root,map_mul,AlgHom.commutes]
  rfl

/-- The compact ordinary elliptic rotation acts by the expected affine
parameter and root formulas. -/
theorem ellipticRotation_finitePoint (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left)
    (z : FinitePoint .E₀) :
    ∃ w : FinitePoint .E₀, w.val = (-z.val.1,-Complex.I * z.val.2) ∧
      schemeComplexPoints.map (Over.homMk t.hom ht) (finitePointInclusion .E₀ z) =
        finitePointInclusion .E₀ w := by
  obtain ⟨χ,rfl⟩ := (affinePointHomeomorph .E₀).surjective z
  refine ⟨_,ellipticAffineRotation_coordinates χ,?_⟩
  exact map_finitePointInclusion .E₀ (Over.homMk t.hom ht) ellipticAffineRotation hChart χ

/-- The compact quartic elliptic rotation fixes the parameter and
multiplies the normalized root by minus i. -/
theorem quarticRotation_finitePoint (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hGeneric : compactAuxiliaryGenericPoint .E_g ≫ s.hom =
      Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E_g)
    (z : FinitePoint .E_g) :
    ∃ w : FinitePoint .E_g, w.val = (z.val.1,-Complex.I * z.val.2) ∧
      schemeComplexPoints.map (Over.homMk s.hom hs) (finitePointInclusion .E_g z) =
        finitePointInclusion .E_g w := by
  obtain ⟨χ,rfl⟩ := (affinePointHomeomorph .E_g).surjective z
  refine ⟨_,gaussianQuarticAffineRotation_coordinates χ,?_⟩
  exact map_finitePointInclusion .E_g (Over.homMk s.hom hs)
    (gaussianQuarticAffineRotation.restrictScalars ℂ) (compactQuarticRotation_restrict s hs hGeneric) χ

private theorem power_map_finitePoint (b : AuxiliaryCurve) (d : End (compactOver b))
    (a c : ℂ)
    (h : ∀ z : FinitePoint b, ∃ w : FinitePoint b, w.val = (a*z.val.1,c*z.val.2) ∧
      schemeComplexPoints.map d.asHom (finitePointInclusion b z) = finitePointInclusion b w)
    (z : FinitePoint b) (n : ℕ) :
    ∃ w : FinitePoint b, w.val = (a^n*z.val.1,c^n*z.val.2) ∧
      schemeComplexPoints.map (d^n).asHom (finitePointInclusion b z) = finitePointInclusion b w := by
  induction n with
  | zero =>
    refine ⟨z,by simp,?_⟩
    change (finitePointInclusion b z) ≫ (d^0).asHom = _
    rw [pow_zero]
    exact Category.comp_id _
  | succ n ih =>
    obtain ⟨w,hValue,hMap⟩ := ih
    obtain ⟨v,hValue',hMap'⟩ := h w
    refine ⟨v,?_,?_⟩
    · rw [hValue',hValue,pow_succ',pow_succ',mul_assoc,mul_assoc]
    · change (finitePointInclusion b z) ≫ (d^(n+1)).asHom = _
      rw [pow_succ']
      change (finitePointInclusion b z) ≫ (d^n).asHom ≫ d.asHom = _
      rw [← Category.assoc]
      change schemeComplexPoints.map d.asHom (schemeComplexPoints.map (d^n).asHom (finitePointInclusion b z)) = _
      rw [hMap,hMap']

theorem ellipticRotation_power_finitePoint (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left)
    (z : FinitePoint .E₀) (n : ℕ) :
    let d : End (compactOver .E₀) := End.of (Over.homMk t.hom ht)
    let r : End (compactOver .E₀) := d^n
    ∃ w : FinitePoint .E₀, w.val = ((-1)^n*z.val.1,(-Complex.I)^n*z.val.2) ∧
      schemeComplexPoints.map r.asHom
        (finitePointInclusion .E₀ z) = finitePointInclusion .E₀ w := by
  apply power_map_finitePoint .E₀ _ (-1) (-Complex.I) _ z n
  intro x
  simpa only [neg_one_mul] using ellipticRotation_finitePoint t ht hChart x

theorem quarticRotation_power_finitePoint (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hGeneric : compactAuxiliaryGenericPoint .E_g ≫ s.hom =
      Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E_g)
    (z : FinitePoint .E_g) (n : ℕ) :
    let d : End (compactOver .E_g) := End.of (Over.homMk s.hom hs)
    let r : End (compactOver .E_g) := d^n
    ∃ w : FinitePoint .E_g, w.val = (z.val.1,(-Complex.I)^n*z.val.2) ∧
      schemeComplexPoints.map r.asHom
        (finitePointInclusion .E_g z) = finitePointInclusion .E_g w := by
  have h₁ (x : FinitePoint .E_g) : ∃ y : FinitePoint .E_g,
      y.val = ((1:ℂ)*x.val.1,-Complex.I*x.val.2) ∧
      schemeComplexPoints.map (Over.homMk s.hom hs) (finitePointInclusion .E_g x) =
        finitePointInclusion .E_g y := by
    simpa only [one_mul] using quarticRotation_finitePoint s hs hGeneric x
  simpa only [one_pow,one_mul] using
    power_map_finitePoint .E_g (End.of (Over.homMk s.hom hs)) 1 (-Complex.I) h₁ z n

#print axioms ellipticRotation_finitePoint
#print axioms quarticRotation_finitePoint
#print axioms ellipticRotation_power_finitePoint
#print axioms quarticRotation_power_finitePoint

end
end MumfordUpstream.GaussianAuxiliaryCurves
