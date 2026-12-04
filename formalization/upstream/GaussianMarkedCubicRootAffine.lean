import MumfordUpstream.GaussianMarkedCubicRootSmooth
import Mathlib.RingTheory.FiniteStability

/-! Coordinate ring of the actual Cartesian pullback of the marked
cubic chart along the punctured root parameter. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial Algebra.TensorProduct
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open Mumford.CubicDivisorTransition
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 450000

variable (p : IncidenceIndex → ℂ)

private abbrev P := ℂ[X]
private abbrev A := MumfordUpstream.GaussianAuxiliaryCurves.ParameterUnitRing
private abbrev L := PuncturedSquareRootRing
private abbrev S := AlgebraicCubicChartRing p
private abbrev U := MarkedAlgebraicCubicChartRing p
private abbrev T := GaussianSqrtRing p
private abbrev J := Ideal.Quotient.mkₐ ℂ (Ideal.span {algebraicCubicChartEquation p})

def markedCubicParameterHom : P →ₐ[ℂ] U p :=
  Polynomial.aeval (algebraMap (S p) (U p) (J p (MvPolynomial.X 5)))

def rootCubicParameterHom : P →ₐ[ℂ] L :=
  ((Algebra.algHom A A L).restrictScalars ℂ).comp
    (Polynomial.aeval (puncturedParameterCoordinate ^ 2))

local instance : Algebra P (U p) := (markedCubicParameterHom p).toRingHom.toAlgebra
local instance rootCubicParameterAlgebra : Algebra P L := rootCubicParameterHom.toRingHom.toAlgebra
local instance (priority := 2000) : SMul P L := rootCubicParameterAlgebra.toSMul

local instance : IsScalarTower ℂ P (U p) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun z => ((markedCubicParameterHom p).commutes z).symm))

local instance : IsScalarTower ℂ P L :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun z => (rootCubicParameterHom.commutes z).symm))

abbrev MarkedRootCubicRing := U p ⊗[P] L

theorem markedCubicParameterHom_spec :
    Spec.map (CommRingCat.ofHom (markedCubicParameterHom p).toRingHom) =
      (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left := by
  let f : P →ₐ[ℂ] S p := Polynomial.aeval (J p (MvPolynomial.X 5))
  let g := Algebra.algHom ℂ (S p) (U p)
  have h : g.comp f = markedCubicParameterHom p := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, f, Polynomial.aeval_X, markedCubicParameterHom]
    rfl
  change _ = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp]
  exact congrArg (fun h : P →ₐ[ℂ] U p => Spec.map (CommRingCat.ofHom h.toRingHom)) h.symm

theorem rootCubicParameterHom_spec :
    Spec.map (CommRingCat.ofHom rootCubicParameterHom.toRingHom) = squareRootParameterToCubic := by
  let f := CommRingCat.ofHom (Polynomial.aeval (puncturedParameterCoordinate ^ 2) : P →ₐ[ℂ] A).toRingHom
  let g := CommRingCat.ofHom (algebraMap A L)
  exact Spec.map_comp f g

private abbrev rootLeft : Spec (.of (MarkedRootCubicRing p)) ⟶ Spec (.of (U p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (U p) (MarkedRootCubicRing p)))

private abbrev rootRight : Spec (.of (MarkedRootCubicRing p)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (includeRight : L →ₐ[P] MarkedRootCubicRing p).toRingHom)

theorem markedRootCubic_isPullback :
    IsPullback (rootLeft p) (rootRight p)
      (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left squareRootParameterToCubic := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct P (U p) L)
  exact (rootCubicParameterHom_spec ▸ markedCubicParameterHom_spec p ▸ h)

/-- The verified affine presentation of the actual marked Cartesian
base change. -/
def markedRootCubicAffineIso : Spec (.of (MarkedRootCubicRing p)) ≅ markedBaseChangedCubicChart p :=
  (markedRootCubic_isPullback p).isoPullback

theorem markedRootCubicRing_reduced (hp : Function.Injective p) : IsReduced (MarkedRootCubicRing p) := by
  let : AlgebraicGeometry.IsReduced (markedBaseChangedCubicChart p) := markedBaseChangedCubicChart_reduced p hp
  exact (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (markedRootCubicAffineIso p).hom)

variable (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)

private abbrev actual := gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet

def gaussianToMarkedRootCubicAffine : Spec (.of (T p)) ⟶ Spec (.of (MarkedRootCubicRing p)) :=
  actual p hp h₀ h₁ hdet ≫ (markedRootCubicAffineIso p).inv

theorem gaussianToMarkedRootCubicAffine_fst :
    gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet ≫ rootLeft p =
      (gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet).left := by
  let f := (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left
  let e := markedRootCubicAffineIso p
  let g := pullback.fst f squareRootParameterToCubic
  let F := actual p hp h₀ h₁ hdet
  have h : e.hom ≫ g = rootLeft p :=
    (markedRootCubic_isPullback p).isoPullback_hom_fst
  have hr : e.inv ≫ rootLeft p = g :=
    (congrArg (e.inv ≫ ·) h.symm).trans (Iso.inv_hom_id_assoc e g)
  have hF : F ≫ g = (gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet).left :=
    pullback.lift_fst _ _ _
  exact (Category.assoc F e.inv (rootLeft p)).trans ((congrArg (F ≫ ·) hr).trans hF)

theorem gaussianToMarkedRootCubicAffine_snd :
    gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet ≫ rootRight p =
      gaussianSqrtChartToPuncturedRoot p := by
  let f := (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left
  let e := markedRootCubicAffineIso p
  let g := pullback.snd f squareRootParameterToCubic
  let F := actual p hp h₀ h₁ hdet
  have h : e.hom ≫ g = rootRight p :=
    (markedRootCubic_isPullback p).isoPullback_hom_snd
  have hr : e.inv ≫ rootRight p = g :=
    (congrArg (e.inv ≫ ·) h.symm).trans (Iso.inv_hom_id_assoc e g)
  have hF : F ≫ g = gaussianSqrtChartToPuncturedRoot p := pullback.lift_snd _ _ _
  exact (Category.assoc F e.inv (rootRight p)).trans ((congrArg (F ≫ ·) hr).trans hF)

private abbrev nativeRingMap := (Spec.preimage (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet)).hom

theorem nativeRingMap_fst (x : U p) :
    nativeRingMap p hp h₀ h₁ hdet (algebraMap (U p) (MarkedRootCubicRing p) x) =
      markedCubicChartAlgHom p hp h₀ h₁ hdet x := by
  have h := gaussianToMarkedRootCubicAffine_fst p hp h₀ h₁ hdet
  have he : Spec.map ((CommRingCat.ofHom (algebraMap (U p) (MarkedRootCubicRing p))) ≫
      Spec.preimage (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet)) =
      Spec.map (CommRingCat.ofHom (markedCubicChartAlgHom p hp h₀ h₁ hdet).toRingHom) := by
    rw [Spec.map_comp, Spec.map_preimage]
    exact h
  have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  exact RingHom.congr_fun hr x

theorem nativeRingMap_snd (x : L) :
    nativeRingMap p hp h₀ h₁ hdet ((includeRight : L →ₐ[P] MarkedRootCubicRing p) x) =
      (Spec.preimage (gaussianSqrtChartToPuncturedRoot p)).hom x := by
  have h := gaussianToMarkedRootCubicAffine_snd p hp h₀ h₁ hdet
  have he : Spec.map ((CommRingCat.ofHom (includeRight : L →ₐ[P] MarkedRootCubicRing p).toRingHom) ≫
      Spec.preimage (gaussianToMarkedRootCubicAffine p hp h₀ h₁ hdet)) =
      Spec.map (Spec.preimage (gaussianSqrtChartToPuncturedRoot p)) := by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact h
  have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  exact RingHom.congr_fun hr x

/-- The coordinate map of the actual native comparison over the common
punctured root line. -/
def gaussianMarkedRootCubicAlgHom : MarkedRootCubicRing p →ₐ[ℂ] T p where
  __ := nativeRingMap p hp h₀ h₁ hdet
  commutes' z := by
    change nativeRingMap p hp h₀ h₁ hdet
      (algebraMap (U p) (MarkedRootCubicRing p) (algebraMap ℂ (U p) z)) = _
    rw [nativeRingMap_fst, AlgHom.commutes]

theorem gaussianMarkedRootCubicAlgHom_marked (x : U p) :
    gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet (algebraMap (U p) (MarkedRootCubicRing p) x) =
      markedCubicChartAlgHom p hp h₀ h₁ hdet x :=
  nativeRingMap_fst p hp h₀ h₁ hdet x

def markedRootCubicCoordinate (j : Fin 6) : MarkedRootCubicRing p :=
  algebraMap (U p) (MarkedRootCubicRing p) (algebraMap (S p) (U p) (J p (MvPolynomial.X j)))

def markedRootCubicRoot : MarkedRootCubicRing p :=
  (includeRight : L →ₐ[P] MarkedRootCubicRing p) (AdjoinRoot.root puncturedSquareRootPolynomial)

theorem markedRootCubicCoordinate_parameter :
    markedRootCubicCoordinate p 5 = markedRootCubicRoot p ^ 4 := by
  let i : L →ₐ[P] MarkedRootCubicRing p := includeRight
  have hx : rootCubicParameterHom (X : P) = AdjoinRoot.root puncturedSquareRootPolynomial ^ 4 := by
    rw [puncturedRoot_pow_four]
    unfold rootCubicParameterHom
    rw [AlgHom.comp_apply, Polynomial.aeval_X, map_pow]
  have hf : markedCubicParameterHom p (X : P) = algebraMap (S p) (U p) (J p (MvPolynomial.X 5)) :=
    Polynomial.aeval_X _
  calc
    _ = algebraMap (U p) (MarkedRootCubicRing p) (algebraMap P (U p) X) :=
      congrArg (algebraMap (U p) (MarkedRootCubicRing p)) hf.symm
    _ = algebraMap P (MarkedRootCubicRing p) X := (IsScalarTower.algebraMap_apply P (U p) _ X).symm
    _ = i (algebraMap P L X) := (i.commutes X).symm
    _ = i (AdjoinRoot.root puncturedSquareRootPolynomial ^ 4) := congrArg i hx
    _ = _ := map_pow i _ _

theorem gaussianMarkedRootCubicAlgHom_coordinate (j : Fin 6) :
    gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet (markedRootCubicCoordinate p j) =
      affineCubicCoordinates p j := by
  change nativeRingMap p hp h₀ h₁ hdet (markedRootCubicCoordinate p j) = _
  rw [markedRootCubicCoordinate, nativeRingMap_fst, markedCubicChartAlgHom_map]
  exact cubicChartAlgHom_coordinate p hp h₀ h₁ hdet j

theorem gaussianMarkedRootCubicAlgHom_root :
    gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet (markedRootCubicRoot p) =
      AdjoinRoot.root (gaussianSqrtPolynomial p) := by
  change nativeRingMap p hp h₀ h₁ hdet (markedRootCubicRoot p) = _
  rw [markedRootCubicRoot, nativeRingMap_snd]
  exact gaussianSqrtChartToPuncturedRoot_preimage_root p

theorem markedRootCubicRing_finiteType : Algebra.FiniteType ℂ (MarkedRootCubicRing p) := by
  let hU := markedCubicChart_finiteType p
  let hA : Algebra.FiniteType ℂ A := inferInstance
  let : Algebra.FiniteType ℂ L := hA.equiv puncturedRootParameterEquiv
  let : Algebra.FiniteType P L := Algebra.FiniteType.of_restrictScalars_finiteType ℂ P L
  exact Algebra.FiniteType.trans hU (inferInstance : Algebra.FiniteType (U p) (MarkedRootCubicRing p))

private abbrev includeMarkedCubic : U p →ₐ[ℂ] MarkedRootCubicRing p :=
  Algebra.algHom ℂ (U p) (MarkedRootCubicRing p)

private abbrev includeMarkedRoot : L →ₐ[ℂ] MarkedRootCubicRing p :=
  (includeRight : L →ₐ[P] MarkedRootCubicRing p).restrictScalars ℂ

private theorem markedRootCubicCharacter_ext {f g : MarkedRootCubicRing p →ₐ[ℂ] ℂ}
    (h : ∀ j, f (markedRootCubicCoordinate p j) = g (markedRootCubicCoordinate p j))
    (hr : f (markedRootCubicRoot p) = g (markedRootCubicRoot p)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · let α := f.comp (includeMarkedCubic p)
    let β := g.comp (includeMarkedCubic p)
    have he : α = β := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (markedCubicDenominator p))
      let ι := Algebra.algHom ℂ (S p) (U p)
      have ht : α.comp ι = β.comp ι := by
        have hP : (α.comp ι).comp (J p) = (β.comp ι).comp (J p) :=
          MvPolynomial.algHom_ext h
        apply AlgHom.ext
        intro z
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact DFunLike.congr_fun hP w
      exact congrArg AlgHom.toRingHom ht
    exact congrArg AlgHom.toRingHom he
  · exact congrArg AlgHom.toRingHom
      (puncturedRootCharacter_ext (f := f.comp (includeMarkedRoot p))
        (g := g.comp (includeMarkedRoot p)) hr)

/-- Every closed point of the actual marked Cartesian base change lifts
through the native Gaussian comparison. -/
theorem exists_gaussianMarkedRootCharacter (η : MarkedRootCubicRing p →ₐ[ℂ] ℂ) :
    ∃ χ : GaussianSqrtRing p →ₐ[ℂ] ℂ,
      χ.comp (gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet) = η := by
  let u := η (markedRootCubicRoot p)
  let x (j : Fin 6) := η (markedRootCubicCoordinate p j)
  let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
    (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
  have hu : u ≠ 0 := puncturedRootCharacter_ne_zero (η.comp (includeMarkedRoot p))
  have hParameter : x 5 = u ^ 4 := by
    change η (markedRootCubicCoordinate p 5) = _
    rw [markedRootCubicCoordinate_parameter, map_pow]
  let θ := η.comp ((includeMarkedCubic p).comp (Algebra.algHom ℂ (S p) (U p)))
  have hθ : θ.comp (J p) = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun j => (MvPolynomial.aeval_X x j).symm
  have hzer : MvPolynomial.aeval x (algebraicCubicChartEquation p) = 0 := by
    rw [← hθ]
    have hz : J p (algebraicCubicChartEquation p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change θ (J p (algebraicCubicChartEquation p)) = 0
    rw [hz, map_zero]
  have he : infinityEquation (coefficients (branchPlaneRows p) (u ^ 4))
      (x 0) 1 (x 1) (x 2) (x 3) (x 4) = 0 := by
    rw [eval_cubicChartEquation p x, hParameter] at hzer
    exact hzer
  have hm : (∀ j, F.eval (p j) ≠ 0) ∧ F.coeff 3 ≠ 0 ∧ x 3 ≠ 0 ∧ x 3 ≠ 1 :=
    markedCubicCharacter_nonvanishing p (η.comp (includeMarkedCubic p))
  obtain ⟨χ, hχ, hC⟩ := exists_gaussianCharacter_of_markedCubic p hp h₀ h₁ hdet u (x 0) (x 1) (x 2)
    (x 3) (x 4) hu hm.2.2.1 hm.2.2.2 he hm.1 hm.2.1
  refine ⟨χ, markedRootCubicCharacter_ext p ?_ ?_⟩
  · intro j
    change χ (gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet (markedRootCubicCoordinate p j)) = x j
    rw [gaussianMarkedRootCubicAlgHom_coordinate]
    have hj := congrFun hC j
    fin_cases j <;> first | exact hj | exact hj.trans hParameter.symm
  · change χ (gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet (markedRootCubicRoot p)) = u
    rw [gaussianMarkedRootCubicAlgHom_root]
    exact hχ

/-- The exact left coordinate algebra embeds in the Gaussian root chart.
This applies to all marked fibres, including repeated cubic roots. -/
theorem gaussianMarkedRootCubicAlgHom_injective :
    Function.Injective (gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet) := by
  intro a b hab
  let : IsReduced (MarkedRootCubicRing p) := markedRootCubicRing_reduced p hp
  let : Algebra.FiniteType ℂ (MarkedRootCubicRing p) := markedRootCubicRing_finiteType p
  apply sub_eq_zero.mp
  apply MumfordUpstream.ComplexCharacterDetection.eq_zero_of_all_algebraHom (K := ℂ)
  intro η
  obtain ⟨χ, rfl⟩ := exists_gaussianMarkedRootCharacter p hp h₀ h₁ hdet η
  rw [AlgHom.comp_apply, map_sub, hab, sub_self, map_zero]

#print axioms markedRootCubicAffineIso
#print axioms markedRootCubicRing_reduced
#print axioms gaussianMarkedRootCubicAlgHom_coordinate
#print axioms gaussianMarkedRootCubicAlgHom_root
#print axioms gaussianMarkedRootCubicAlgHom_injective

end

end MumfordUpstream.GaussianCompactCubicChart
