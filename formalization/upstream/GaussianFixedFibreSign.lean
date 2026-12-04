import MumfordUpstream.GaussianRootFibreSign

/-! The original fixed Gaussian fibre and the marked cubic map to
the same sign on the variable affine cubic coordinates. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev s (p : IncidenceIndex → ℂ) := gaussianSqrtChartToPuncturedRoot p
private abbrev b (p : IncidenceIndex → ℂ) := (gaussianSqrtChartMap p).left
private abbrev τ (p : IncidenceIndex → ℂ) := (gaussianSqrtChartSign p).left
private abbrev σ (p : IncidenceIndex → ℂ) := (gaussianWeierstrassOddOpen p).left
private abbrev a (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) := (gaussianRootFibre_original p r).isoPullback
private abbrev π (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) := pullback.fst (s p) (rootParameterPoint r)

theorem gaussianRootFibreOriginal_sign (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    gaussianRootFibreSign p r ≫ (a p r).hom = (a p r).hom ≫ originalGaussianFibreSign p r := by
  let hs := gaussianRootFibre_original p r
  let e := a p r
  apply pullback.hom_ext
  · have h := hs.isoPullback_hom_fst
    let fst' := pullback.fst (Spec.map (CommRingCat.ofHom
      (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom))
      (Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom))
    change (gaussianRootFibreSign p r ≫ e.hom) ≫ pullback.fst _ _ =
      (e.hom ≫ originalGaussianFibreSign p r) ≫ pullback.fst _ _
    calc
      _ = gaussianRootFibreSign p r ≫ π p r ≫ b p := by rw [Category.assoc]; exact congrArg (_ ≫ ·) h
      _ = π p r ≫ τ p ≫ b p := by rw [← Category.assoc, gaussianRootFibreSign_fst, Category.assoc]
      _ = π p r ≫ b p ≫ σ p := congrArg (π p r ≫ ·) (gaussianSqrtChartSign_projection p)
      _ = (π p r ≫ b p) ≫ σ p := (Category.assoc _ _ _).symm
      _ = (e.hom ≫ fst') ≫ σ p := congrArg (· ≫ σ p) h.symm
      _ = e.hom ≫ (originalGaussianFibreSign p r ≫ fst') :=
        (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (originalGaussianFibreSign_fst p r).symm)
      _ = _ := (Category.assoc _ _ _).symm
  · simp only [Category.assoc, originalGaussianFibreSign_snd, hs.isoPullback_hom_snd, gaussianRootFibreSign_snd]

theorem gaussianRootFibreOriginal_inv_sign (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    originalGaussianFibreSign p r ≫ (a p r).inv = (a p r).inv ≫ gaussianRootFibreSign p r := by
  let e := a p r
  have h := gaussianRootFibreOriginal_sign p r
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id, h, e.inv_hom_id_assoc]

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) (r : RootParameterCharacter)

/-- The map from the original fixed Gaussian fibre to the variable
affine cubic is equivariant for the original covering sign. -/
theorem originalGaussianFibreCompactIso_affine_sign :
    let c := rootCubicParameter r
    let e := originalGaussianFibreCompactIso p hp h₀ h₁ hdet r
    let j := pullback.snd (markedAlgebraicCubicChartOpen p).left (cubicChartSpecializationMap p c)
    let φ := e.hom ≫ j ≫ cubicChartSpecializationMap p c
    originalGaussianFibreSign p r ≫ φ = φ ≫ (algebraicCubicChartSign p).left := by
  intro c e j φ
  have hφ : φ = (a p r).inv ≫ π p r ≫ (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left :=
    originalGaussianFibreCompactIso_affine_projection p hp h₀ h₁ hdet r
  have he := congrArg Over.Hom.left (gaussianToAlgebraicCubicChart_equivariant p hp h₀ h₁ hdet)
  have hs : τ p ≫ (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left =
      (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left ≫ (algebraicCubicChartSign p).left := he
  rw [hφ, ← Category.assoc, gaussianRootFibreOriginal_inv_sign, Category.assoc,
    ← Category.assoc (gaussianRootFibreSign p r), gaussianRootFibreSign_fst, Category.assoc, hs]
  simp only [Category.assoc]

#print axioms gaussianRootFibreOriginal_sign
#print axioms originalGaussianFibreCompactIso_affine_sign

end
end MumfordUpstream.GaussianCompactCubicChart
