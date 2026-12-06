import MumfordUpstream.CubicCertifiedParameterRing
import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.ScalarIntegralFamily

/-! Every complex character of a principal parameter line is the normalized scalar evaluation. -/

namespace MumfordUpstream.CubicAmbientTopology

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem polynomialLineCharacter_eq (d : ℂ[X]) (e : Localization.Away d →ₐ[ℂ] ℂ) :
    ∃ (t : ℂ) (ht : d.eval t ≠ 0), e = polynomialOpenEvalComplex d t ht := by
  let t := e (algebraMap ℂ[X] (Localization.Away d) X)
  let e₀ := e.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (Localization.Away d))
  have h₀ : e₀ = Polynomial.aeval t := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  have hEval (p : ℂ[X]) : e (algebraMap ℂ[X] (Localization.Away d) p) = p.eval t := by
    change e₀ p = p.eval t
    rw [h₀, Polynomial.aeval_def]
    rfl
  have ht : d.eval t ≠ 0 := by
    rw [← hEval]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map e).ne_zero
  refine ⟨t,ht,?_⟩
  first | apply AlgHom.toRingHom_injective | apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro p
  change e (algebraMap ℂ[X] (Localization.Away d) p) =
    polynomialOpenEval d t ht (algebraMap ℂ[X] (Localization.Away d) p)
  rw [polynomialOpenEval_algebraMap,hEval]

#print axioms polynomialLineCharacter_eq

/-- All scheme morphisms from the complex point to the line over `ℂ`
are the normalized evaluations used in the coefficient algebra. -/
theorem polynomialLinePoint_eq (d : ℂ[X]) (p : Spec (.of ℂ) ⟶ Spec (.of (Localization.Away d)))
    (hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d))) = 𝟙 _) :
    ∃ (t : ℂ) (ht : d.eval t ≠ 0),
      p = Spec.map (CommRingCat.ofHom (polynomialOpenEvalComplex d t ht).toRingHom) := by
  let B := affineSchemeOver ℂ (Localization.Away d)
  let z : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ B := Over.homMk p hp
  let E := affineComplexPointsOverEquiv (Localization.Away d)
  let e := E.symm z
  have he := congrArg Over.Hom.left (E.apply_symm_apply z)
  change (affineComplexPointsOverEquiv (Localization.Away d) e).left = p at he
  rw [affineComplexPointsOverEquiv_left] at he
  obtain ⟨t,ht,ht'⟩ := polynomialLineCharacter_eq d e
  exact ⟨t,ht,he.symm.trans (congrArg (fun c : Localization.Away d →ₐ[ℂ] ℂ =>
    Spec.map (CommRingCat.ofHom c.toRingHom)) ht')⟩

/-- Integrality can be checked on the actual complex scalar values in
the prescribed principal window, with no additional point classification. -/
theorem smoothPrincipalLineFamily_isIntegral_of_evaluations {X : Scheme.{0}} (d : ℂ[X]) (hd : d ≠ 0)
    (f : X ⟶ Spec (.of (Localization.Away d))) [Smooth f]
    (h : ∀ t : ℂ, ∀ ht : d.eval t ≠ 0,
      IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (polynomialOpenEvalComplex d t ht).toRingHom)))) :
    IsIntegral X := by
  refine smoothPrincipalLineFamily_isIntegral_of_scalarFibres d hd f (fun p hp => ?_)
  obtain ⟨t,ht,rfl⟩ := polynomialLinePoint_eq d p hp
  exact h t ht

#print axioms smoothPrincipalLineFamily_isIntegral_of_evaluations

end
end MumfordUpstream.CubicAmbientTopology
