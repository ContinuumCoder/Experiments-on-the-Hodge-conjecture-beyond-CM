import MumfordUpstream.GaussianAuxiliaryEllipticModels
import MumfordUpstream.GaussianParameterUnitBoundary

/-! The Gaussian rotation on the finite affine chart of the actual
quartic elliptic factor. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev A := AffineRing .E_g
private abbrev W := CurveField .E_g
private abbrev R := ℂ[X]
private abbrev η := affineEmbedding .E_g
private abbrev u := finiteRootCoordinate .E_g
private abbrev a := algebraMap ℂ A (-Complex.I)

private theorem quarticAffineRotation_relation :
    (affinePolynomial .E_g).eval₂ (algebraMap R A) (a * u) = 0 := by
  simp only [affinePolynomial,coverDegree,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  have ha : a^4 = 1 := by
    rw [← map_pow]
    have h : (-Complex.I)^4 = 1 := by
      rw [show (-Complex.I)^4 = (Complex.I ^ 2)^2 by ring,Complex.I_sq]
      norm_num
    rw [h,map_one]
  rw [mul_pow,ha,one_mul]
  have h := AdjoinRoot.eval₂_root (affinePolynomial .E_g)
  change (AdjoinRoot.root (affinePolynomial .E_g)) ^ 4 -
    AdjoinRoot.of (affinePolynomial .E_g) (radicand .E_g) = 0
  simpa only [affinePolynomial,coverDegree,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] using h

/-- The rotation sends the normalized root to minus i times itself
and fixes the finite parameter. -/
def gaussianQuarticAffineRotation : A →ₐ[R] A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R A) (a * u) quarticAffineRotation_relation

theorem gaussianQuarticAffineRotation_root : gaussianQuarticAffineRotation u = a * u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem affineEmbedding_quarticRoot : η u = root .E_g := by
  change η (AdjoinRoot.root (affinePolynomial .E_g)) = _
  rw [← AdjoinRoot.mk_X,affineEmbedding_mk,map_X,AdjoinRoot.mk_X]

private theorem affineRotation_comp_embedding :
    (η.restrictScalars ℂ).comp (gaussianQuarticAffineRotation.restrictScalars ℂ) =
      gaussianAuxiliaryQuarticDeck.toAlgHom.comp (η.restrictScalars ℂ) := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change η (gaussianQuarticAffineRotation (algebraMap R A X)) =
      gaussianAuxiliaryQuarticDeck (η (algebraMap R A X))
    rw [gaussianQuarticAffineRotation.commutes,η.commutes]
    exact gaussianAuxiliaryQuarticDeck_parameter.symm
  · change η (gaussianQuarticAffineRotation u) = gaussianAuxiliaryQuarticDeck (η u)
    rw [gaussianQuarticAffineRotation_root,map_mul,affineEmbedding_quarticRoot,
      gaussianAuxiliaryQuarticDeck_root]
    have h : η a = -(algebraMap ℂ W Complex.I) :=
      ((η.restrictScalars ℂ).commutes (-Complex.I)).trans (map_neg _ _)
    exact congrArg (fun x : W => x * root .E_g) h

private theorem affineQuarticGeneric_dominant :
    IsDominant (Spec.map (CommRingCat.ofHom η.toRingHom)) := by
  constructor
  change DenseRange (PrimeSpectrum.comap η.toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  have hx0 : η x = 0 := hx
  have hz : x = 0 := affineEmbedding_injective .E_g (hx0.trans (map_zero η).symm)
  simpa only [hz] using (nilradical A).zero_mem

/-- The compact geometric rotation restricts to the corresponding
map on the original affine chart. -/
theorem compactQuarticRotation_restrict
    (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hξ : compactAuxiliaryGenericPoint .E_g ≫ s.hom =
      Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E_g) :
    compactFiniteChart .E_g ≫ s.hom =
      Spec.map (CommRingCat.ofHom gaussianQuarticAffineRotation.toRingHom) ≫ compactFiniteChart .E_g := by
  let j := compactFiniteChart .E_g
  let f := Spec.map (CommRingCat.ofHom η.toRingHom)
  let π := compactStructureMap .E_g
  let t := Spec.map (CommRingCat.ofHom gaussianQuarticAffineRotation.toRingHom)
  let g := Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom)
  let : IsProper π := compactStructureMap_isProper .E_g
  let : IsDominant f := affineQuarticGeneric_dominant
  have hChart : f ≫ j = compactAuxiliaryGenericPoint .E_g := compactFiniteChart_generic .E_g
  have hAffine : f ≫ t = g ≫ f := by
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun k : A →ₐ[ℂ] W => Spec.map (CommRingCat.ofHom k.toRingHom))
      affineRotation_comp_embedding
  change j ≫ s.hom = t ≫ j
  apply ext_of_isDominant_of_isSeparated π _ f
  · rw [← Category.assoc,hChart,hξ,← Category.assoc,hAffine,Category.assoc,hChart]
  · have hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
      (compactFiniteChartOver .E_g).w
    rw [Category.assoc,hs,Category.assoc,hj,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun k : ℂ →+* A => Spec.map (CommRingCat.ofHom k))
      (gaussianQuarticAffineRotation.restrictScalars ℂ).comp_algebraMap.symm

#print axioms compactQuarticRotation_restrict

end
end MumfordUpstream.GaussianAuxiliaryCurves
