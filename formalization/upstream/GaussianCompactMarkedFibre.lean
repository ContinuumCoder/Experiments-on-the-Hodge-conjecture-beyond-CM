import MumfordUpstream.GaussianCubicCompactSpecialization
import MumfordUpstream.GaussianMarkedCubicIso

/-! The marked Gaussian fiber over a complex root-parameter point is
an open subscheme of its fixed compact cubic. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open CubicCompactAffineChart CubicAlgebraicDivisorGlobal
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 550000

private abbrev V := PuncturedSquareRootRing

abbrev RootParameterCharacter := V →ₐ[ℂ] ℂ

def rootParameterPoint (r : RootParameterCharacter) : Spec (.of ℂ) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom r.toRingHom)

abbrev rootCubicParameter (r : RootParameterCharacter) : ℂ :=
  (r (AdjoinRoot.root puncturedSquareRootPolynomial)) ^ 4

theorem rootParameterPoint_cubic (r : RootParameterCharacter) :
    rootParameterPoint r ≫ squareRootParameterToCubic = cubicFixedParameterPoint (rootCubicParameter r) := by
  simp only [rootParameterPoint, squareRootParameterToCubic, ← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change r (algebraMap _ V ((Polynomial.aeval (puncturedParameterCoordinate ^ 2)) (C a))) =
      eval (rootCubicParameter r) (C a)
    rw [Polynomial.aeval_C, eval_C, ← IsScalarTower.algebraMap_apply ℂ _ V, AlgHom.commutes]
    rfl
  · change r (algebraMap _ V ((Polynomial.aeval (puncturedParameterCoordinate ^ 2)) X)) = _
    rw [Polynomial.aeval_X, map_pow]
    change r ((algebraMap _ V puncturedParameterCoordinate) ^ 2) = eval (rootCubicParameter r) X
    have h : (AdjoinRoot.root puncturedSquareRootPolynomial) ^ 4 =
        (algebraMap _ V puncturedParameterCoordinate) ^ 2 := puncturedRoot_pow_four
    rw [← h, map_pow, eval_X]

variable (p : IncidenceIndex → ℂ)

private abbrev j := (markedAlgebraicCubicChartOpen p).left
private abbrev b := (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left

/-- The same marking applied to the actual fixed compact cubic chart. -/
abbrev markedCompactAffineChart (param : ℂ) :=
  pullback (j p) (cubicChartSpecializationMap p param)

def markedCompactChartInclusion (param : ℂ) :
    markedCompactAffineChart p param ⟶ cubicDivisorScheme (cubicCoefficientsAt p param) :=
  pullback.snd _ _ ≫ compactCubicAffineOpen _

instance markedCompactChartInclusion_open (param : ℂ) :
    IsOpenImmersion (markedCompactChartInclusion p param) := by
  unfold markedCompactChartInclusion
  have : IsOpenImmersion (pullback.snd (j p) (cubicChartSpecializationMap p param)) :=
    MorphismProperty.pullback_snd _ _ (markedAlgebraicCubicChartOpen_isOpenImmersion p)
  infer_instance

private theorem markedCompact_isPullback (param : ℂ) :
    IsPullback (pullback.fst (j p) (cubicChartSpecializationMap p param))
      (pullback.snd (j p) (cubicChartSpecializationMap p param) ≫ fixedCubicAffineStructure p param)
      (b p) (cubicFixedParameterPoint param) :=
  (IsPullback.of_hasPullback _ _).paste_vert (cubicChartSpecialization_isPullback p param)

variable (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)

private abbrev f := gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet
private abbrev q : markedBaseChangedCubicChart p ⟶ Spec (.of V) :=
  pullback.snd (b p) squareRootParameterToCubic

set_option backward.isDefEq.respectTransparency false in
private theorem compare_over_root :
    f p hp h₀ h₁ hdet ≫ q p = gaussianSqrtChartToPuncturedRoot p := by
  change gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet ≫ pullback.snd _ _ = _
  unfold gaussianToMarkedBaseChangedCubicChart
  exact pullback.lift_snd _ _ _

abbrev gaussianRootFibre (r : RootParameterCharacter) :=
  pullback (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r)

private def gaussianRootFibreMap (r : RootParameterCharacter) :
    gaussianRootFibre p r ⟶ pullback (q p) (rootParameterPoint r) :=
  pullback.map _ _ _ _ (f p hp h₀ h₁ hdet) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (compare_over_root p hp h₀ h₁ hdet).symm) (by simp)

private def gaussianRootFibreIso (r : RootParameterCharacter) :
    gaussianRootFibre p r ≅ pullback (q p) (rootParameterPoint r) := by
  letI : IsIso (gaussianRootFibreMap p hp h₀ h₁ hdet r) := by
    unfold gaussianRootFibreMap
    exact @pullback.map_isIso Scheme _ _ _ _ _ _ _
      (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r) inferInstance
      (q p) (rootParameterPoint r) inferInstance (f p hp h₀ h₁ hdet) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (compare_over_root p hp h₀ h₁ hdet).symm) (by simp)
      (gaussianToMarkedBaseChangedCubicChart_isIso p hp h₀ h₁ hdet) inferInstance inferInstance
  exact asIso (gaussianRootFibreMap p hp h₀ h₁ hdet r)

private theorem markedRootFibre_isPullback (r : RootParameterCharacter) :
    IsPullback (pullback.fst (q p) (rootParameterPoint r) ≫ pullback.fst (b p) squareRootParameterToCubic)
      (pullback.snd (q p) (rootParameterPoint r)) (b p) (cubicFixedParameterPoint (rootCubicParameter r)) :=
  (rootParameterPoint_cubic r) ▸ (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- The marked branch-free Gaussian fiber is the marked open of the
projective cubic with coefficient equal to the fourth power of the root. -/
def gaussianRootFibreCompactIso (r : RootParameterCharacter) :
    gaussianRootFibre p r ≅ markedCompactAffineChart p (rootCubicParameter r) :=
  gaussianRootFibreIso p hp h₀ h₁ hdet r ≪≫
    (markedRootFibre_isPullback p r).isoIsPullback _ _ (markedCompact_isPullback p (rootCubicParameter r))

open MumfordUpstream.GaussianAuxiliaryCurves

def rootOriginalCharacter (r : RootParameterCharacter) : ParameterUnitRing →ₐ[ℂ] ℂ :=
  r.comp ((Algebra.algHom ParameterUnitRing ParameterUnitRing V).restrictScalars ℂ)

theorem rootOriginalCharacter_parameter (r : RootParameterCharacter) :
    rootOriginalCharacter r puncturedParameterCoordinate = (r (AdjoinRoot.root puncturedSquareRootPolynomial)) ^ 2 := by
  have h : AdjoinRoot.mk puncturedSquareRootPolynomial (X ^ 2 - C puncturedParameterCoordinate) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  change r (AdjoinRoot.of puncturedSquareRootPolynomial puncturedParameterCoordinate) =
    (r (AdjoinRoot.root puncturedSquareRootPolynomial)) ^ 2
  exact (congrArg r h.symm).trans (map_pow _ _ _)

/-- The original Gaussian fiber at the point determined by the chosen square root. -/
abbrev originalGaussianFibre (r : RootParameterCharacter) :=
  pullback (Spec.map (CommRingCat.ofHom (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom))
    (Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom))

theorem gaussianRootFibre_original (r : RootParameterCharacter) :
    IsPullback (pullback.fst (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r) ≫
      (gaussianSqrtChartMap p).left) (pullback.snd (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r))
      (Spec.map (CommRingCat.ofHom (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom))
      (Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom)) := by
  have h : rootParameterPoint r ≫ Spec.map (CommRingCat.ofHom (algebraMap ParameterUnitRing V)) =
      Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom) := by
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap ParameterUnitRing V))
      (CommRingCat.ofHom r.toRingHom)).symm
  exact h ▸ (IsPullback.of_hasPullback _ _).paste_horiz (gaussianSqrtChart_isPullback p)

/-- For the original Gaussian parameter (c=r^2), the branch-free
fiber is the indicated open subscheme of the compact cubic with coefficient (c^2). -/
def originalGaussianFibreCompactIso (r : RootParameterCharacter) :
    originalGaussianFibre p r ≅ markedCompactAffineChart p (rootCubicParameter r) :=
  (gaussianRootFibre_original p r).isoPullback.symm ≪≫ gaussianRootFibreCompactIso p hp h₀ h₁ hdet r

private theorem gaussianRootFibreIso_structure (r : RootParameterCharacter) :
    (gaussianRootFibreIso p hp h₀ h₁ hdet r).hom ≫ pullback.snd (q p) (rootParameterPoint r) =
      pullback.snd (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r) := by
  change gaussianRootFibreMap p hp h₀ h₁ hdet r ≫ pullback.snd _ _ = _
  unfold gaussianRootFibreMap pullback.map
  rw [pullback.lift_snd, Category.comp_id]

theorem originalGaussianFibreCompactIso_structure (r : RootParameterCharacter) :
    (originalGaussianFibreCompactIso p hp h₀ h₁ hdet r).hom ≫
      (pullback.snd _ _ ≫ fixedCubicAffineStructure p (rootCubicParameter r)) =
      pullback.snd _ _ := by
  let hs := markedRootFibre_isPullback p r
  let ht := markedCompact_isPullback p (rootCubicParameter r)
  let ee := hs.isoIsPullback _ _ ht
  have he : ee.hom ≫ (pullback.snd _ _ ≫ fixedCubicAffineStructure p (rootCubicParameter r)) =
      pullback.snd (q p) (rootParameterPoint r) :=
    hs.isoIsPullback_hom_snd _ _ ht
  change (((gaussianRootFibre_original p r).isoPullback.inv ≫
    (gaussianRootFibreIso p hp h₀ h₁ hdet r).hom ≫ ee.hom) ≫
    (pullback.snd _ _ ≫ fixedCubicAffineStructure p (rootCubicParameter r))) = _
  simp only [Category.assoc]
  rw [he, gaussianRootFibreIso_structure]
  exact (gaussianRootFibre_original p r).isoPullback_inv_snd

/-- The comparison on the fixed fibre projects to the original
variable affine cubic coordinate map. -/
theorem originalGaussianFibreCompactIso_affine_projection (r : RootParameterCharacter) :
    (originalGaussianFibreCompactIso p hp h₀ h₁ hdet r).hom ≫
      pullback.snd (j p) (cubicChartSpecializationMap p (rootCubicParameter r)) ≫
      cubicChartSpecializationMap p (rootCubicParameter r) =
    (gaussianRootFibre_original p r).isoPullback.inv ≫
      pullback.fst (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r) ≫
      (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left := by
  let hR := markedRootFibre_isPullback p r
  let hT := markedCompact_isPullback p (rootCubicParameter r)
  let e := hR.isoIsPullback _ _ hT
  let u := (gaussianRootFibre_original p r).isoPullback.inv
  let w := (gaussianRootFibreIso p hp h₀ h₁ hdet r).hom
  let pr := pullback.snd (j p) (cubicChartSpecializationMap p (rootCubicParameter r))
  let π := pullback.fst (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r)
  let l := pullback.fst (q p) (rootParameterPoint r)
  let m := pullback.fst (b p) squareRootParameterToCubic
  let j₀ := pullback.fst (j p) (cubicChartSpecializationMap p (rootCubicParameter r))
  have he : e.hom ≫ j₀ = l ≫ m := hR.isoIsPullback_hom_fst _ _ hT
  have hpullback : pr ≫ cubicChartSpecializationMap p (rootCubicParameter r) = j₀ ≫ j p :=
    pullback.condition.symm
  have hFirst : w ≫ pullback.fst (q p) (rootParameterPoint r) =
      pullback.fst (gaussianSqrtChartToPuncturedRoot p) (rootParameterPoint r) ≫ f p hp h₀ h₁ hdet := by
    change gaussianRootFibreMap p hp h₀ h₁ hdet r ≫ pullback.fst _ _ = _
    exact pullback.lift_fst _ _ _
  have h₂ : f p hp h₀ h₁ hdet ≫ pullback.fst (b p) squareRootParameterToCubic ≫ j p =
      (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left := by
    let uC := gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet
    let vC := (gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet).left
    have hProj : uC ≫ m = vC := pullback.lift_fst _ _ _
    calc
      _ = (uC ≫ m) ≫ j p := (Category.assoc uC m _).symm
      _ = vC ≫ j p := congrArg (· ≫ j p) hProj
      _ = _ := congrArg Over.Hom.left (gaussianToMarkedCubic_inclusion p hp h₀ h₁ hdet)
  change (u ≫ w ≫ e.hom) ≫ (pr ≫ cubicChartSpecializationMap p (rootCubicParameter r)) = u ≫ π ≫ _
  calc
    _ = u ≫ w ≫ (e.hom ≫ j₀) ≫ j p := by rw [hpullback]; simp only [Category.assoc]
    _ = u ≫ (w ≫ l) ≫ m ≫ j p := by rw [he]; simp only [Category.assoc]
    _ = u ≫ π ≫ (f p hp h₀ h₁ hdet ≫ m ≫ j p) := by
      rw [hFirst]
      exact congrArg (u ≫ ·) (Category.assoc π (f p hp h₀ h₁ hdet) (m ≫ j p))
    _ = _ := congrArg (fun z => u ≫ π ≫ z) h₂

/-- The original branch-free Weierstrass fiber maps to the compact cubic
over the specified complex base. -/
theorem originalGaussianFibreCompactIso_over (r : RootParameterCharacter) :
    ((originalGaussianFibreCompactIso p hp h₀ h₁ hdet r).hom ≫
      markedCompactChartInclusion p (rootCubicParameter r)) ≫
      (CubicAlgebraicBaseProjection.cubicDivisorProjection _ ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ) =
      pullback.snd _ _ := by
  simp only [markedCompactChartInclusion, Category.assoc, compactCubicAffineOpen_over]
  exact (Category.assoc _ _ _).symm.trans (originalGaussianFibreCompactIso_structure p hp h₀ h₁ hdet r)

#print axioms gaussianRootFibreCompactIso
#print axioms markedCompactChartInclusion_open
#print axioms originalGaussianFibreCompactIso
#print axioms originalGaussianFibreCompactIso_over
#print axioms originalGaussianFibreCompactIso_affine_projection

end

end MumfordUpstream.GaussianCompactCubicChart
