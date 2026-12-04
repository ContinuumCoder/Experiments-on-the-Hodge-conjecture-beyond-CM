import MumfordUpstream.GaussianMarkedInverseCoordinates

/-! The branch-free Gaussian chart and the marked cubic chart become
isomorphic after the common punctured square-root base change. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 550000

variable (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)

private abbrev W := WeierstrassRing p
private abbrev A := WeierstrassOpenRing p
private abbrev T := GaussianSqrtRing p
private abbrev R := MarkedRootCubicRing p
private abbrev β := algebraMap (A p) (T p)
private abbrev γ := gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet

private theorem eval₂_zero_of_injective {B S U : Type*} [CommRing B] [CommRing S] [CommRing U]
    (g : S →+* U) (hg : Function.Injective g) (F : B[X]) (f : B →+* S) (x : S)
    (f' : B →+* U) (x' : U) (hf : g.comp f = f') (hx : g x = x')
    (h : F.eval₂ f' x' = 0) : F.eval₂ f x = 0 := by
  apply hg
  rw [Polynomial.hom_eval₂, hf, hx, h, map_zero]

private def recoveredBaseHom : WeierstrassBase →ₐ[ℂ] R p :=
  MvPolynomial.aeval (recoveredGaussianBaseCoordinates p)

private theorem recoveredBaseHom_comp :
    ((γ p hp h₀ h₁ hdet).comp (recoveredBaseHom p)).toRingHom = (β p).comp (openBase p) := by
  let F := AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)
  let b := Algebra.algHom ℂ (W p) (A p)
  let c := (Algebra.algHom (A p) (A p) (T p)).restrictScalars ℂ
  have h : (γ p hp h₀ h₁ hdet).comp (recoveredBaseHom p) = c.comp (b.comp F) := by
    apply MvPolynomial.algHom_ext
    intro j
    change γ p hp h₀ h₁ hdet (MvPolynomial.aeval (recoveredGaussianBaseCoordinates p) (MvPolynomial.X j)) =
      β p (openBase p (MvPolynomial.X j))
    rw [MvPolynomial.aeval_X, recoveredGaussianBaseCoordinates_map]
  exact congrArg AlgHom.toRingHom h

include hp h₀ h₁ hdet in
private theorem recoveredWeierstrassEquation :
    (weierstrassEquation p).eval₂ (recoveredBaseHom p : WeierstrassBase →+* R p)
      (recoveredGaussianOrdinate p) = 0 := by
  let g := (γ p hp h₀ h₁ hdet).toRingHom
  refine eval₂_zero_of_injective g (gaussianMarkedRootCubicAlgHom_injective p hp h₀ h₁ hdet)
    (weierstrassEquation p) (recoveredBaseHom p).toRingHom (recoveredGaussianOrdinate p)
    ((β p).comp (openBase p)) (β p (openRoot p)) (recoveredBaseHom_comp p hp h₀ h₁ hdet)
    (recoveredGaussianOrdinate_map p hp h₀ h₁ hdet) ?_
  let f := (β p).comp (algebraMap (W p) (A p))
  exact (Polynomial.hom_eval₂ (weierstrassEquation p) (AdjoinRoot.of (weierstrassEquation p)) f
      (AdjoinRoot.root (weierstrassEquation p))).symm.trans
    ((congrArg f (AdjoinRoot.eval₂_root (weierstrassEquation p))).trans (map_zero f))

private def recoveredWeierstrass : W p →ₐ[ℂ] R p :=
  AdjoinRoot.liftAlgHom (weierstrassEquation p) (recoveredBaseHom p) (recoveredGaussianOrdinate p)
    (recoveredWeierstrassEquation p hp h₀ h₁ hdet)

private theorem recoveredWeierstrass_comp :
    (γ p hp h₀ h₁ hdet).comp (recoveredWeierstrass p hp h₀ h₁ hdet) =
      ((Algebra.algHom (A p) (A p) (T p)).restrictScalars ℂ).comp (Algebra.algHom ℂ (W p) (A p)) := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change γ p hp h₀ h₁ hdet (recoveredWeierstrass p hp h₀ h₁ hdet (AdjoinRoot.of (weierstrassEquation p) z)) =
      β p (openBase p z)
    have h : recoveredWeierstrass p hp h₀ h₁ hdet (AdjoinRoot.of (weierstrassEquation p) z) =
        recoveredBaseHom p z := AdjoinRoot.liftAlgHom_of _ _ _ _ _
    exact (congrArg (γ p hp h₀ h₁ hdet) h).trans
      (RingHom.congr_fun (recoveredBaseHom_comp p hp h₀ h₁ hdet) z)
  · change γ p hp h₀ h₁ hdet (recoveredWeierstrass p hp h₀ h₁ hdet (AdjoinRoot.root (weierstrassEquation p))) =
      β p (openRoot p)
    have h : recoveredWeierstrass p hp h₀ h₁ hdet (AdjoinRoot.root (weierstrassEquation p)) =
        recoveredGaussianOrdinate p := AdjoinRoot.liftAlgHom_root _ _ _ _
    exact (congrArg (γ p hp h₀ h₁ hdet) h).trans (recoveredGaussianOrdinate_map p hp h₀ h₁ hdet)

private theorem recoveredWeierstrassDenominator_isUnit :
    IsUnit (recoveredWeierstrass p hp h₀ h₁ hdet (weierstrassDenominator p)) := by
  let : Algebra.FiniteType ℂ (R p) := markedRootCubicRing_finiteType p
  apply MumfordUpstream.ComplexCharacterDetection.isUnit_of_all_algebraHom_nonzero (K := ℂ)
  intro η
  obtain ⟨χ, rfl⟩ := exists_gaussianMarkedRootCharacter p hp h₀ h₁ hdet η
  have h := DFunLike.congr_fun (recoveredWeierstrass_comp p hp h₀ h₁ hdet) (weierstrassDenominator p)
  change χ (γ p hp h₀ h₁ hdet (recoveredWeierstrass p hp h₀ h₁ hdet (weierstrassDenominator p))) ≠ 0
  change γ p hp h₀ h₁ hdet (recoveredWeierstrass p hp h₀ h₁ hdet (weierstrassDenominator p)) =
    β p (algebraMap (W p) (A p) (weierstrassDenominator p)) at h
  rw [h]
  exact (((IsLocalization.Away.algebraMap_isUnit (S := A p) (weierstrassDenominator p)).map (β p)).map χ).ne_zero

private def recoveredWeierstrassOpen : A p →ₐ[ℂ] R p :=
  IsLocalization.Away.liftAlgHom (weierstrassDenominator p)
    (recoveredWeierstrassDenominator_isUnit p hp h₀ h₁ hdet)

private theorem recoveredWeierstrassOpen_comp :
    (γ p hp h₀ h₁ hdet).comp (recoveredWeierstrassOpen p hp h₀ h₁ hdet) =
      (Algebra.algHom (A p) (A p) (T p)).restrictScalars ℂ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (weierstrassDenominator p))
  apply RingHom.ext
  intro z
  change γ p hp h₀ h₁ hdet (recoveredWeierstrassOpen p hp h₀ h₁ hdet (algebraMap (W p) (A p) z)) =
    β p (algebraMap (W p) (A p) z)
  rw [recoveredWeierstrassOpen, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact DFunLike.congr_fun (recoveredWeierstrass_comp p hp h₀ h₁ hdet) z

private theorem recoveredSquareRootEquation :
    (gaussianSqrtPolynomial p).eval₂ (recoveredWeierstrassOpen p hp h₀ h₁ hdet : A p →+* R p)
      (markedRootCubicRoot p) = 0 := by
  let g := (γ p hp h₀ h₁ hdet).toRingHom
  exact eval₂_zero_of_injective g (gaussianMarkedRootCubicAlgHom_injective p hp h₀ h₁ hdet)
    (gaussianSqrtPolynomial p) (recoveredWeierstrassOpen p hp h₀ h₁ hdet).toRingHom
    (markedRootCubicRoot p) (β p) (AdjoinRoot.root (gaussianSqrtPolynomial p))
    (congrArg AlgHom.toRingHom (recoveredWeierstrassOpen_comp p hp h₀ h₁ hdet))
    (gaussianMarkedRootCubicAlgHom_root p hp h₀ h₁ hdet) (AdjoinRoot.eval₂_root _)

private def rootComparisonInverse : T p →ₐ[ℂ] R p :=
  AdjoinRoot.liftAlgHom (gaussianSqrtPolynomial p) (recoveredWeierstrassOpen p hp h₀ h₁ hdet)
    (markedRootCubicRoot p) (recoveredSquareRootEquation p hp h₀ h₁ hdet)

private theorem rootComparisonInverse_comp_right :
    (γ p hp h₀ h₁ hdet).comp (rootComparisonInverse p hp h₀ h₁ hdet) = AlgHom.id ℂ (T p) := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change γ p hp h₀ h₁ hdet (rootComparisonInverse p hp h₀ h₁ hdet (AdjoinRoot.of (gaussianSqrtPolynomial p) z)) = β p z
    have h : rootComparisonInverse p hp h₀ h₁ hdet (AdjoinRoot.of (gaussianSqrtPolynomial p) z) =
        recoveredWeierstrassOpen p hp h₀ h₁ hdet z := AdjoinRoot.liftAlgHom_of _ _ _ _ _
    exact (congrArg (γ p hp h₀ h₁ hdet) h).trans
      (DFunLike.congr_fun (recoveredWeierstrassOpen_comp p hp h₀ h₁ hdet) z)
  · change γ p hp h₀ h₁ hdet (rootComparisonInverse p hp h₀ h₁ hdet (AdjoinRoot.root (gaussianSqrtPolynomial p))) = _
    have h : rootComparisonInverse p hp h₀ h₁ hdet (AdjoinRoot.root (gaussianSqrtPolynomial p)) =
        markedRootCubicRoot p := AdjoinRoot.liftAlgHom_root _ _ _ _
    exact (congrArg (γ p hp h₀ h₁ hdet) h).trans
      (gaussianMarkedRootCubicAlgHom_root p hp h₀ h₁ hdet)

/-- The explicit regular coordinate substitution gives an isomorphism
of the named affine coordinate algebras. -/
def markedCubicGaussianRootAlgEquiv : R p ≃ₐ[ℂ] T p :=
  AlgEquiv.ofAlgHom (γ p hp h₀ h₁ hdet) (rootComparisonInverse p hp h₀ h₁ hdet)
    (rootComparisonInverse_comp_right p hp h₀ h₁ hdet) (by
      apply AlgHom.ext
      intro z
      apply gaussianMarkedRootCubicAlgHom_injective p hp h₀ h₁ hdet
      exact DFunLike.congr_fun (rootComparisonInverse_comp_right p hp h₀ h₁ hdet)
        (γ p hp h₀ h₁ hdet z))

/-- The original comparison morphism is an isomorphism on the whole
marked chart of the cubic after the common root-parameter base change. -/
theorem gaussianToMarkedBaseChangedCubicChart_isIso :
    IsIso (gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet) := by
  let e := (markedCubicGaussianRootAlgEquiv p hp h₀ h₁ hdet).toCommRingCatIso
  have h : Spec.map e.hom = gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet :=
    Spec.map_preimage (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet)
  let : IsIso (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet) :=
    h ▸ (inferInstance : IsIso (Spec.map e.hom))
  have he : gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet ≫ (markedRootCubicAffineIso p).hom =
      gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet := by
    change (gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet ≫ (markedRootCubicAffineIso p).inv) ≫ _ = _
    simp
  exact he ▸ (inferInstance : IsIso
    (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet ≫ (markedRootCubicAffineIso p).hom))

#print axioms markedCubicGaussianRootAlgEquiv
#print axioms gaussianToMarkedBaseChangedCubicChart_isIso

end

end MumfordUpstream.GaussianCompactCubicChart
