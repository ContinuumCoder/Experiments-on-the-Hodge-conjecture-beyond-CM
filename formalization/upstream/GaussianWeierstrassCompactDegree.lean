import MumfordUpstream.GaussianWeierstrassGenericDegree
import MumfordUpstream.GaussianWeierstrassGraphComparison

/-! Transfer of the exact affine residue degree to the proper projective
comparison morphism. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (p : IncidenceIndex → ℂ)

private abbrev U := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev W := gaussianWeierstrassProjective p

/-- An open chart of the proper comparison determines its generic point
and its residue degree in the actual projective Weierstrass model. -/
theorem projectiveComparison_genericDegree (hp : Function.Injective p)
    (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
    (q : R.toOver ⟶ W p) (j : U p ⟶ R.toOver)
    (hj : IsOpenImmersion j.left)
    (hchart : j ≫ q = gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassProjectiveOpen p) :
    q.left (genericPoint R.carrier) = genericPoint (W p).left ∧
      q.left.residueDegree (genericPoint R.carrier) = 1536 := by
  let : IsIntegral (U p).left := gaussianOrderedAffine_isIntegral p hp
  let : IsIntegral (affineSchemeOver ℂ (WeierstrassOpenRing p)).left :=
    inferInstanceAs (IsIntegral (Spec (.of (WeierstrassOpenRing p))))
  let : IsIntegral R.toOver.left := inferInstanceAs (IsIntegral R.carrier)
  let : IsOpenImmersion j.left := hj
  let : IsOpenImmersion (gaussianWeierstrassProjectiveOpen p).left :=
    gaussianWeierstrassProjectiveOpen_isOpenImmersion p
  let f := gaussianWeierstrassOpenMap p
  let w := gaussianWeierstrassProjectiveOpen p
  have h : j.left ≫ q.left = f.left ≫ w.left := congrArg Over.Hom.left hchart
  constructor
  · have h₁ := congrArg (fun z : (U p).left ⟶ (W p).left => z (genericPoint (U p).left)) h
    change q.left (j.left (genericPoint (U p).left)) = w.left (f.left (genericPoint (U p).left)) at h₁
    rw [genericPoint_eq_of_isOpenImmersion j.left, gaussianWeierstrassOpenMap_genericPoint p hp,
      genericPoint_eq_of_isOpenImmersion w.left] at h₁
    exact h₁
  · have h₁ := congrArg (fun z : (U p).left ⟶ (W p).left => z.residueDegree (genericPoint (U p).left)) h
    rw [ResidueDegree.Construction.residueDegree_pre_immersion,
      ResidueDegree.Construction.residueDegree_post_immersion, genericPoint_eq_of_isOpenImmersion j.left,
      gaussianWeierstrassOpenMap_residueDegree p hp] at h₁
    exact h₁

theorem exists_gaussianWeierstrassSmoothComparison_of_degree (hp : Function.Injective p) :
    ∃ (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
        (q : R.toOver ⟶ W p) (j : U p ⟶ R.toOver),
      IsProper q.left ∧ IsOpenImmersion j.left ∧
        j ≫ q = gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassProjectiveOpen p ∧
        q.left (genericPoint R.carrier) = genericPoint (W p).left ∧
        q.left.residueDegree (genericPoint R.carrier) = 1536 := by
  obtain ⟨R, r, q, j, hr, hq, hj, ha, h₀, h₁, h₂, h₃⟩ := exists_gaussianWeierstrassSmoothComparison p hp
  exact ⟨R, q, j, hq, hj, h₁, projectiveComparison_genericDegree p hp R q j hj h₁⟩

#print axioms exists_gaussianWeierstrassSmoothComparison_of_degree

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
