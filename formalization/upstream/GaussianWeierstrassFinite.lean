import MumfordUpstream.GaussianWeierstrassIntegralCoordinates
import MumfordUpstream.GaussianCompactGraphProjective

/-! Finiteness of the scheme morphism given by the Gaussian quotient
coordinates on the marked open. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped TensorProduct BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 6000

private abbrev A := OrderedAffineRing
private abbrev B := WeierstrassOpenRing

attribute [local instance] orderedWeierstrassAlgebra

variable (p : IncidenceIndex → ℂ)

private theorem scalar_isIntegral (z : ℂ) : IsIntegral (B p) (algebraMap ℂ (A p) z) := by
  rw [IsScalarTower.algebraMap_apply ℂ (B p) (A p)]
  exact isIntegral_algebraMap

private theorem polynomialAlgHom_isIntegral (G : ℂ[X] →ₐ[ℂ] A p)
    (hX : IsIntegral (B p) (G X)) (z : ℂ[X]) : IsIntegral (B p) (G z) := by
  induction z using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes]
    exact (scalar_isIntegral p a).mul (hX.pow n)

private theorem adjoinRootAlgHom_isIntegral {D : Type*} [CommRing D] [Algebra ℂ D]
    {f : D[X]} (G : AdjoinRoot f →ₐ[ℂ] A p)
    (hBase : ∀ z : D, IsIntegral (B p) (G (AdjoinRoot.of f z)))
    (hRoot : IsIntegral (B p) (G (AdjoinRoot.root f))) (z : AdjoinRoot f) : IsIntegral (B p) (G z) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow]
    exact (hBase a).mul (hRoot.pow n)

private theorem awayAlgHom_isIntegral {D S : Type*} [CommRing D] [Algebra ℂ D]
    [CommRing S] [Algebra D S] [Algebra ℂ S] [IsScalarTower ℂ D S]
    {d : D} [IsLocalization.Away d S] (G : S →ₐ[ℂ] A p) (u : (A p)ˣ)
    (hU : G (algebraMap D S d) = (u : A p))
    (hBase : ∀ z : D, IsIntegral (B p) (G (algebraMap D S z)))
    (hInv : IsIntegral (B p) (↑u⁻¹ : A p)) (z : S) : IsIntegral (B p) (G z) := by
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj d z
  have hm := congrArg G hg
  rw [map_mul, map_pow, hU] at hm
  have hz : G z = G (algebraMap D S g) * (↑u⁻¹ : A p) ^ n := calc
    G z = (G z * (u : A p) ^ n) * (↑u⁻¹ : A p) ^ n := by
      rw [mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
    _ = _ := by rw [hm]
  rw [hz]
  exact (hBase g).mul (hInv.pow n)

private theorem orderedCurve_isIntegral (i : Fin 3) (z : OrderedCurveRing p) :
    IsIntegral (B p) (orderedCurveAffineInclusion p i z) := by
  let D := UnbranchedBaseRing .gaussian p
  let f := unbranchedEquation .gaussian p
  let G := orderedCurveAffineInclusion p i
  let H := G.comp (AdjoinRoot.ofAlgHom ℂ f)
  let K := H.comp (Algebra.algHom ℂ ℂ[X] D)
  have hX : IsIntegral (B p) (K X) := orderedParameter_isIntegral p i
  have hr : (sourceCurveRoot p i : A p) = G (AdjoinRoot.root f) := by
    change G (↑(unbranchedCoveringUnit .gaussian p) : OrderedCurveRing p) = _
    rw [unbranchedCoveringUnit_val]
  have he : G (AdjoinRoot.root f) ^ 4 = H (algebraMap ℂ[X] D (coverBranchPolynomial .gaussian p)) := by
    have h : AdjoinRoot.mk f (X ^ 4 - C (unbranchedRadicand .gaussian p : D)) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    have h' := congrArg G h
    change G (AdjoinRoot.root f ^ 4) =
      G (AdjoinRoot.of f (unbranchedRadicand .gaussian p : D)) at h'
    rw [map_pow] at h'
    exact h'
  have hU : H (algebraMap ℂ[X] D (coverBranchPolynomial .gaussian p)) =
      (sourceCurveRoot p i ^ 4 : (A p)ˣ) := by
    rw [Units.val_pow_eq_pow_val, hr]
    exact he.symm
  have hInv : IsIntegral (B p) ((↑((sourceCurveRoot p i ^ 4)⁻¹) : A p)) := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact (orderedCurveRoot_inv_isIntegral p i).pow _
  refine adjoinRootAlgHom_isIntegral p G (fun w => ?_) ?_ z
  · exact awayAlgHom_isIntegral p H (sourceCurveRoot p i ^ 4) hU
      (polynomialAlgHom_isIntegral p K hX) hInv w
  · rw [← hr]
    exact orderedCurveRoot_isIntegral p i

private def auxiliaryInclusion (b : AuxiliaryCurve) : AuxiliaryOpenRing b →ₐ[ℂ] A p :=
  match b with
  | .E₀ => ellipticAffineInclusion p
  | .E_g => gaussianAffineInclusion p

private theorem auxiliary_isIntegral (b : AuxiliaryCurve) (z : AuxiliaryOpenRing b) :
    IsIntegral (B p) (auxiliaryInclusion p b z) := by
  let G := auxiliaryInclusion p b
  let H := G.comp (Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b))
  let K := H.comp (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b))
  let u : (A p)ˣ := match b with
    | .E₀ => Units.map (ellipticAffineInclusion p).toMonoidHom ellipticParameterFactor
    | .E_g => sourceSProductUnit p
  have hX : IsIntegral (B p) (K X) := by
    cases b
    · exact ellipticParameter_isIntegral p
    · exact auxiliaryParameter_isIntegral p
  have hRoot : IsIntegral (B p) (H (AdjoinRoot.root (affinePolynomial b))) := by
    cases b
    · exact ellipticRoot_isIntegral p
    · exact gaussianNormalizedRoot_isIntegral p
  have hU : G (algebraMap (AffineRing b) (AuxiliaryOpenRing b) (auxiliaryOpenDenominator b)) = (u : A p) := by
    cases b
    · change sourceEllipticX p = (↑(Units.map (ellipticAffineInclusion p).toMonoidHom ellipticParameterFactor) : A p)
      rw [Units.coe_map, ellipticParameterFactor_val]
      rfl
    · change gaussianAffineInclusion p (openCoordinateMap .E_g
        (finiteParameterCoordinate .E_g * (finiteParameterCoordinate .E_g - 1))) = (sourceSProductUnit p : A p)
      simp only [sourceSProductUnit_val, map_mul, map_sub, map_one, sourceS]
  have hInv : IsIntegral (B p) (↑u⁻¹ : A p) := by
    cases b
    · exact ellipticParameter_inv_isIntegral p
    · exact auxiliaryDenominator_inv_isIntegral p
  exact awayAlgHom_isIntegral p G u hU
    (fun w => adjoinRootAlgHom_isIntegral p H (polynomialAlgHom_isIntegral p K hX) hRoot w) hInv z

private theorem tensorAlgHom_isIntegral {D E : Type*} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] (F : D ⊗[ℂ] E →ₐ[ℂ] A p)
    (hLeft : ∀ d : D, IsIntegral (B p) (F (d ⊗ₜ[ℂ] (1 : E))))
    (hRight : ∀ e : E, IsIntegral (B p) (F ((1 : D) ⊗ₜ[ℂ] e)))
    (z : D ⊗[ℂ] E) : IsIntegral (B p) (F z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact isIntegral_zero
  | tmul d e =>
    have he : (d ⊗ₜ[ℂ] (1 : E)) * ((1 : D) ⊗ₜ[ℂ] e) = d ⊗ₜ[ℂ] e := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← he, map_mul]
    exact (hLeft d).mul (hRight e)
  | add x y hx hy => rw [map_add]; exact hx.add hy

theorem orderedAffine_isIntegral : Algebra.IsIntegral (B p) (A p) := by
  let C := OrderedCurveRing p
  let E := AuxiliaryOpenRing .E₀ ⊗[ℂ] AuxiliaryOpenRing .E_g
  let T₁ := C ⊗[ℂ] E
  let T₂ := C ⊗[ℂ] T₁
  let i₁ : T₂ →ₐ[ℂ] A p := Algebra.TensorProduct.includeRight
  let i₂ : T₁ →ₐ[ℂ] A p := i₁.comp Algebra.TensorProduct.includeRight
  let i₃ : E →ₐ[ℂ] A p := i₂.comp Algebra.TensorProduct.includeRight
  constructor
  intro x
  exact tensorAlgHom_isIntegral p (AlgHom.id ℂ (A p))
    (orderedCurve_isIntegral p 0) (fun y =>
      tensorAlgHom_isIntegral p i₁ (orderedCurve_isIntegral p 1) (fun z =>
        tensorAlgHom_isIntegral p i₂ (orderedCurve_isIntegral p 2) (fun w =>
          tensorAlgHom_isIntegral p i₃ (auxiliary_isIntegral p .E₀) (auxiliary_isIntegral p .E_g) w) z) y) x

/-- The original branch-free Weierstrass map is a finite morphism of schemes. -/
theorem gaussianWeierstrassOpenMap_isFinite : IsFinite (gaussianWeierstrassOpenMap p).left := by
  let : Smooth (affineSchemeOver ℂ (A p)).hom := gaussianOrderedAffine_smooth p
  have hType : (algebraMap ℂ (A p)).FiniteType := by
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (affineSchemeOver ℂ (A p)).hom)
  let : Algebra.FiniteType ℂ (A p) := RingHom.finiteType_algebraMap.mp hType
  have hRelType : Algebra.FiniteType (B p) (A p) :=
    Algebra.FiniteType.of_restrictScalars_finiteType (R := ℂ) (S := B p) (A := A p)
  have hFin : Module.Finite (B p) (A p) :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨orderedAffine_isIntegral p, hRelType⟩
  change IsFinite (Spec.map (CommRingCat.ofHom (weierstrassOpenMapAlgHom p).toRingHom))
  exact (IsFinite.SpecMap_iff _).mpr hFin

private theorem parameterPullback_isFinite {S : Scheme}
    {U W L T : Over S} (a : U ⟶ L) (b : W ⟶ L)
    (f : U ⟶ W) (c : T ⟶ L) (ha : f ≫ b = a) (hf : IsFinite f.left) :
    IsFinite (pullback.map a c b c f (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans ha.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).left := by
  let g := pullback.map a c b c f (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ha.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₁ : g ≫ pullback.fst b c = pullback.fst a c ≫ f := by
    simp [g, pullback.map]
  have h₂ : g ≫ pullback.snd b c = pullback.snd a c := by
    simp [g, pullback.map]
  have h₃ : IsPullback (g ≫ pullback.snd b c) (pullback.fst a c) c (f ≫ b) := by
    rw [h₂, ha]
    exact (IsPullback.of_hasPullback a c).flip
  have h := IsPullback.of_right h₃ h₁ (IsPullback.of_hasPullback b c).flip
  exact MorphismProperty.of_isPullback (P := @IsFinite) (h.flip.map (Over.forget _)) hf

/-- Finiteness holds for each fixed parameter obtained by base change. -/
theorem gaussianWeierstrassFixedOpenMap_isFinite (c : schemeComplexPoints compactPeriodParameterLine) :
    IsFinite (gaussianWeierstrassFixedOpenMap p c).left :=
  parameterPullback_isFinite _ _ _ _ (gaussianWeierstrassOpenMap_parameter p)
    (gaussianWeierstrassOpenMap_isFinite p)

#print axioms gaussianWeierstrassOpenMap_isFinite
#print axioms gaussianWeierstrassFixedOpenMap_isFinite

end

end MumfordUpstream.GaussianWeierstrassScheme
