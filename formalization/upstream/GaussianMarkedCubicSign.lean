import MumfordUpstream.GaussianMarkedCubicIso
import MumfordUpstream.GaussianAlgebraicCubicSign

/-! The double-cover involution on the marked cubic after square-root
base change. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 450000

variable (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)

private abbrev f := gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet

private def comparisonIso :
    (affineSchemeOver ℂ (GaussianSqrtRing p)).left ≅ markedBaseChangedCubicChart p :=
  letI := gaussianToMarkedBaseChangedCubicChart_isIso p hp h₀ h₁ hdet
  asIso (f p hp h₀ h₁ hdet)

private abbrev projectToCubic :
    markedBaseChangedCubicChart p ⟶ (affineSchemeOver ℂ (AlgebraicCubicChartRing p)).left :=
  pullback.fst _ _ ≫ (markedAlgebraicCubicChartOpen p).left

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_projectToCubic :
    f p hp h₀ h₁ hdet ≫ projectToCubic p = (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left := by
  rw [← Category.assoc]
  change (gaussianToMarkedBaseChangedCubicChart p hp h₀ h₁ hdet ≫ pullback.fst _ _) ≫
    (markedAlgebraicCubicChartOpen p).left = _
  unfold gaussianToMarkedBaseChangedCubicChart
  rw [pullback.lift_fst]
  exact congrArg Over.Hom.left (gaussianToMarkedCubic_inclusion p hp h₀ h₁ hdet)

private theorem gaussianSqrtOddAlgHom_sq :
    (gaussianSqrtOddAlgHom p).comp (gaussianSqrtOddAlgHom p) = AlgHom.id ℂ (GaussianSqrtRing p) := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change gaussianSqrtOddAlgHom p (gaussianSqrtOddAlgHom p (algebraMap _ (GaussianSqrtRing p) z)) =
      algebraMap _ (GaussianSqrtRing p) z
    rw [gaussianSqrtOdd_base, gaussianSqrtOdd_base]
    exact congrArg (algebraMap (WeierstrassOpenRing p) (GaussianSqrtRing p))
      (DFunLike.congr_fun (gaussianWeierstrassOddAlgHom_sq p) z)
  · change gaussianSqrtOddAlgHom p (gaussianSqrtOddAlgHom p (AdjoinRoot.root (gaussianSqrtPolynomial p))) =
      AdjoinRoot.root (gaussianSqrtPolynomial p)
    rw [gaussianSqrtOdd_root, gaussianSqrtOdd_root]

/-- The covering sign on the actual Gaussian square-root chart is an involution. -/
theorem gaussianSqrtChartSign_sq :
    (gaussianSqrtChartSign p).left ≫ (gaussianSqrtChartSign p).left = 𝟙 _ := by
  simp only [gaussianSqrtChartSign, affineAlgHomOverSpecEquiv_left]
  let g := CommRingCat.ofHom (gaussianSqrtOddAlgHom p).toRingHom
  calc
    _ = Spec.map (g ≫ g) := (Spec.map_comp g g).symm
    _ = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom ((gaussianSqrtOddAlgHom p).comp
        (gaussianSqrtOddAlgHom p)).toRingHom) = 𝟙 _
      rw [gaussianSqrtOddAlgHom_sq]
      exact Spec.map_id _

/-- The marked cubic covering involution on the pullback scheme. -/
def markedBaseChangedCubicSign :
    markedBaseChangedCubicChart p ⟶ markedBaseChangedCubicChart p :=
  let e := comparisonIso p hp h₀ h₁ hdet
  e.inv ≫ (gaussianSqrtChartSign p).left ≫ e.hom

theorem markedBaseChangedCubicSign_sq :
    markedBaseChangedCubicSign p hp h₀ h₁ hdet ≫ markedBaseChangedCubicSign p hp h₀ h₁ hdet = 𝟙 _ := by
  let e := comparisonIso p hp h₀ h₁ hdet
  let a := (gaussianSqrtChartSign p).left
  change (e.inv ≫ a ≫ e.hom) ≫ e.inv ≫ a ≫ e.hom = 𝟙 _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc a a e.hom, gaussianSqrtChartSign_sq, Category.id_comp, Iso.inv_hom_id]

/-- The marked involution agrees on the cubic coordinates with the
covering involution itself. -/
theorem markedBaseChangedCubicSign_project :
    markedBaseChangedCubicSign p hp h₀ h₁ hdet ≫ projectToCubic p =
      projectToCubic p ≫ (algebraicCubicChartSign p).left := by
  let e := comparisonIso p hp h₀ h₁ hdet
  have h : e.hom ≫ projectToCubic p = (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left :=
    comparison_projectToCubic p hp h₀ h₁ hdet
  have he := congrArg Over.Hom.left (gaussianToAlgebraicCubicChart_equivariant p hp h₀ h₁ hdet)
  change (gaussianSqrtChartSign p).left ≫ (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left =
    (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left ≫ (algebraicCubicChartSign p).left at he
  change (e.inv ≫ (gaussianSqrtChartSign p).left ≫ e.hom) ≫ projectToCubic p =
    projectToCubic p ≫ (algebraicCubicChartSign p).left
  rw [Category.assoc, Category.assoc, h, he, ← h]
  simp

#print axioms markedBaseChangedCubicSign_sq
#print axioms markedBaseChangedCubicSign_project

end

end MumfordUpstream.GaussianCompactCubicChart
