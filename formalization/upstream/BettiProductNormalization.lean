import MumfordUpstream.BettiProductProjection
import MumfordUpstream.ExternalKunneth
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe
import OAI.AlgebraicTopology.Singular.HomologyZeroNaturality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Nonvanishing of integration along an actual product projection -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular
open Cohomology.Singular.EvaluationNaturality
open Products.CupCohomology
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Singular homology of the native projective analytification is finite
dimensional over the rationals. -/
theorem projectiveHomology_finite (X : Variety) (n : ℕ) :
    FiniteDimensional ℚ ((Evaluation.singularScalarChains (R := ℚ) (TopCat.of X.analyticSpace)).homology n) := by
  open Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness in
  let : FiniteDimensional ℚ (Basic.singularCohomology (ModuleCat.of ℚ ℚ) (TopCat.of X.analyticSpace) n) :=
    integralProjective_cohomology_finite X n
  exact Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.finite_homology_of_finite_cohomology _ n

/-- If the two projections have an actual product parametrization on complex
points, their exterior cup map is injective in each bidegree. -/
theorem externalCup_injective_of_pointProduct {X Y P : Variety} (first : P.toOver ⟶ X.toOver)
    (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ⟶ TopCat.of P.analyticSpace)
    (he₁ : e ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (p q : ℕ) : Function.Injective (externalCup (pointsMap first) (pointsMap second) p q) := by
  let := projectiveHomology_finite X
  let := projectiveHomology_finite Y
  intro a b h
  have h' := congrArg (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e (p + q)) h
  rw [externalCup_pullback, externalCup_pullback, he₁, he₂] at h'
  exact ExternalKunneth.externalCup_injective (TopCat.of X.analyticSpace) (TopCat.of Y.analyticSpace) p q h'

/-- Top-degree pushforward along a map between path-connected smooth proper
complex varieties is injective, by the corresponding fact in homological
degree zero. -/
theorem pushforward_top_injective {P Y : Variety} [PathConnectedSpace P.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] (second : P.toOver ⟶ Y.toOver)
    (d e : ℕ) (hd : d + 0 = 2 * P.complexDimension) (he : e + 0 = 2 * Y.complexDimension) :
    Function.Injective (pushforward second d e 0 hd he) := by
  let h₀ := singularHomologyPushforward (R := ℚ) (pointsMap second) 0
  let : IsIso h₀ :=
    OAI.AlgebraicTopology.Singular.HomologyZeroNaturality.TopCat.singularHomologyMap_zero_isIso
      (pointsMap second) (ModuleCat.of ℚ ℚ)
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (P.poincareDuality d 0 hd).hom).injective
  apply (ConcreteCategory.bijective_of_isIso h₀).injective
  simpa only [h₀, poincareDuality_pushforward] using congrArg ((Y.poincareDuality e 0 he).hom) hab

private theorem pureTensor_ne_zero {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] {a : U} {b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⊗ₜ[ℚ] b ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ ha
  intro h
  have hh := congrArg ((TensorProduct.lid ℚ V).toLinearMap ∘ₗ
    TensorProduct.map l (LinearMap.id : V →ₗ[ℚ] V)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul, hl, one_smul, map_zero] at hh
  exact hb hh

/-- Pullback of a nonzero top class of the first factor has nonzero
integration in degree zero on the second factor. This fixes the
nonvanishing needed to rescale a product correspondence rationally. -/
theorem pushforward_top_pullback_ne_zero {X Y P : Variety} [PathConnectedSpace P.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ⟶ TopCat.of P.analyticSpace)
    (he₁ : e ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension)
    {a : X.rationalCohomology (2 * X.complexDimension)} (ha : a ≠ 0)
    {b : Y.rationalCohomology (2 * Y.complexDimension)} (hb : b ≠ 0) :
    pushforward second (2 * X.complexDimension) 0 (2 * Y.complexDimension + 0) (by omega) (by omega)
      (pullback first (2 * X.complexDimension) a) ≠ 0 := by
  let d := 2 * X.complexDimension
  let q := 2 * Y.complexDimension
  let ext := externalCup (pointsMap first) (pointsMap second) d q
  intro hzero
  have h := pushforward_externalCup_top first second 0 q hP (by omega) a b
  rw [show pushforward second d 0 (q + 0) (by omega) (by omega) (pullback first d a) = 0 from
    hzero, map_zero, LinearMap.zero_apply] at h
  have h' : ext (a ⊗ₜ[ℚ] b) = 0 :=
    (pushforward_top_injective second (d + q) (0 + q) (by omega) (by omega))
      (h.trans (map_zero _).symm)
  exact pureTensor_ne_zero ha hb
    ((externalCup_injective_of_pointProduct first second e he₁ he₂ d q) (h'.trans (map_zero ext).symm))

#print axioms externalCup_injective_of_pointProduct
#print axioms pushforward_top_injective
#print axioms pushforward_top_pullback_ne_zero

end

end Mumford.Betti
