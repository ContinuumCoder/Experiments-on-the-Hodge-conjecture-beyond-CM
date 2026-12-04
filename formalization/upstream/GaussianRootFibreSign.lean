import MumfordUpstream.GaussianCompactMarkedFibre
import MumfordUpstream.GaussianMarkedCubicSign

/-! The covering signs on the original Gaussian fibre and its
square-root presentation are induced by the same sign on the affine
Weierstrass model. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Mumford.Cubic MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev B (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p
private abbrev A := ParameterUnitRing
private abbrev V := PuncturedSquareRootRing
private abbrev P (p : IncidenceIndex → ℂ) : Spec (.of (B p)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom)
private abbrev σ (p : IncidenceIndex → ℂ) := (gaussianWeierstrassOddOpen p).left
private abbrev τ (p : IncidenceIndex → ℂ) := (gaussianSqrtChartSign p).left
private abbrev b (p : IncidenceIndex → ℂ) := (gaussianSqrtChartMap p).left
private abbrev s (p : IncidenceIndex → ℂ) := gaussianSqrtChartToPuncturedRoot p
private abbrev v : Spec (.of V) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A V))

theorem gaussianWeierstrassOdd_puncturedParameter (p : IncidenceIndex → ℂ) : σ p ≫ P p = P p := by
  let f := (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom
  let g := (gaussianWeierstrassOddAlgHom p).toRingHom
  have hf : g.comp f = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : ℂ[X]))
    apply Polynomial.ringHom_ext
    · intro a
      change g (f (algebraMap ℂ[X] A (C a))) = f (algebraMap ℂ[X] A (C a))
      change gaussianWeierstrassOddAlgHom p (unitParameterAlgHom (weierstrassParameterUnit p)
        (algebraMap ℂ[X] A (C a))) = _
      rw [show algebraMap ℂ[X] A (C a) = algebraMap ℂ A a from rfl, AlgHom.commutes,
        AlgHom.commutes]
      exact ((unitParameterAlgHom (weierstrassParameterUnit p)).commutes a).symm
    · change gaussianWeierstrassOddAlgHom p
        (unitParameterAlgHom (weierstrassParameterUnit p) puncturedParameterCoordinate) = _
      rw [coordinate_pullback, gaussianWeierstrassOdd_parameterUnit]
      exact (coordinate_pullback p).symm
  change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]

theorem gaussianSqrtChartSign_projection (p : IncidenceIndex → ℂ) : τ p ≫ b p = b p ≫ σ p := by
  let a := algebraMap (B p) (GaussianSqrtRing p)
  let c := (gaussianSqrtOddAlgHom p).toRingHom
  let d := (gaussianWeierstrassOddAlgHom p).toRingHom
  change Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom a) =
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom d)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : B p →+* GaussianSqrtRing p => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (gaussianSqrtOdd_base p))

theorem gaussianSqrtChartSign_rootParameter (p : IncidenceIndex → ℂ) : τ p ≫ s p = s p := by
  let a := Spec.preimage (s p)
  let f := (gaussianSqrtOddAlgHom p).toRingHom
  have h : f.comp a.hom = a.hom := by
    apply AdjoinRoot.ringHom_ext
    · have hs : b p ≫ P p = s p ≫ v := (gaussianSqrtChart_isPullback p).w
      have hc : τ p ≫ (s p ≫ v) = s p ≫ v := by
        rw [← hs, ← Category.assoc, gaussianSqrtChartSign_projection, Category.assoc,
          gaussianWeierstrassOdd_puncturedParameter, hs]
      have hc' : Spec.map (CommRingCat.ofHom
          ((f.comp a.hom).comp (algebraMap A V))) = Spec.map (CommRingCat.ofHom
          (a.hom.comp (algebraMap A V))) := by
        simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        rw [show CommRingCat.ofHom a.hom = a from rfl, show Spec.map a = s p from Spec.map_preimage _]
        exact hc
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hc')
    · change gaussianSqrtOddAlgHom p (a.hom (AdjoinRoot.root puncturedSquareRootPolynomial)) =
        a.hom (AdjoinRoot.root puncturedSquareRootPolynomial)
      rw [show a.hom (AdjoinRoot.root puncturedSquareRootPolynomial) =
        AdjoinRoot.root (gaussianSqrtPolynomial p) from gaussianSqrtChartToPuncturedRoot_preimage_root p,
        gaussianSqrtOdd_root]
  change Spec.map (CommRingCat.ofHom f) ≫ s p = s p
  rw [← Spec.map_preimage (s p), ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h)

private abbrev rPoint (r : RootParameterCharacter) : Spec (.of ℂ) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom)

/-- The original sign, at the actual fixed nonzero Gaussian parameter. -/
def originalGaussianFibreSign (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    originalGaussianFibre p r ⟶ originalGaussianFibre p r :=
  pullback.lift (pullback.fst (P p) (rPoint r) ≫ σ p) (pullback.snd (P p) (rPoint r)) (by
    rw [Category.assoc, gaussianWeierstrassOdd_puncturedParameter, pullback.condition])

theorem originalGaussianFibreSign_fst (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    originalGaussianFibreSign p r ≫ pullback.fst (P p) (rPoint r) = pullback.fst (P p) (rPoint r) ≫ σ p :=
  pullback.lift_fst _ _ _

theorem originalGaussianFibreSign_snd (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    originalGaussianFibreSign p r ≫ pullback.snd (P p) (rPoint r) = pullback.snd (P p) (rPoint r) :=
  pullback.lift_snd _ _ _

theorem originalGaussianFibreSign_sq (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    originalGaussianFibreSign p r ≫ originalGaussianFibreSign p r = 𝟙 _ := by
  have h : σ p ≫ σ p = 𝟙 (Spec (.of (B p))) := congrArg Over.Hom.left (gaussianWeierstrassOddOpen_sq p)
  apply pullback.hom_ext
  · rw [Category.assoc, originalGaussianFibreSign_fst, ← Category.assoc, originalGaussianFibreSign_fst,
      Category.assoc, h, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, originalGaussianFibreSign_snd, Category.id_comp]

/-- The same sign on the square-root presentation of that fibre. -/
def gaussianRootFibreSign (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    gaussianRootFibre p r ⟶ gaussianRootFibre p r :=
  pullback.lift (pullback.fst (s p) (rootParameterPoint r) ≫ τ p)
    (pullback.snd (s p) (rootParameterPoint r)) (by
      rw [Category.assoc, gaussianSqrtChartSign_rootParameter, pullback.condition])

theorem gaussianRootFibreSign_fst (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    gaussianRootFibreSign p r ≫ pullback.fst (s p) (rootParameterPoint r) =
      pullback.fst (s p) (rootParameterPoint r) ≫ τ p := pullback.lift_fst _ _ _

theorem gaussianRootFibreSign_snd (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    gaussianRootFibreSign p r ≫ pullback.snd (s p) (rootParameterPoint r) =
      pullback.snd (s p) (rootParameterPoint r) := pullback.lift_snd _ _ _

#print axioms gaussianSqrtChartSign_rootParameter
#print axioms originalGaussianFibreSign_sq
#print axioms gaussianRootFibreSign_snd

end
end MumfordUpstream.GaussianCompactCubicChart
