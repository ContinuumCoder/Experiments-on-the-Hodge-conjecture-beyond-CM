import MumfordUpstream.CyclicPeriodPrimitiveDeckField
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! The scalar characters of the quadratic field action on the actual
primitive part of compact Betti cohomology. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.Hodge.Retract
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ
private abbrev S := (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom

local instance : Module ℚ (compactPeriodBettiH1 b p hp) := Module.compHom _ (algebraMap ℚ ℂ)
local instance : IsScalarTower ℚ ℂ (compactPeriodBettiH1 b p hp) := IsScalarTower.of_compHom ℚ ℂ _

/-- Scalar extension of the actual primitive inclusion in the original curve. -/
def compactPrimitiveBettiInclusion :
    Complexification (P b p hp ζ hζ).range →ₗ[ℂ] compactPeriodBettiH1 b p hp :=
  (bettiComplexificationEquiv (V b p hp) 1).toLinearMap.comp
    ((P b p hp ζ hζ).range.subtype.baseChange ℂ)

theorem compactPrimitiveBettiInclusion_injective :
    Function.Injective (compactPrimitiveBettiInclusion b p hp ζ hζ) :=
  (bettiComplexificationEquiv (V b p hp) 1).injective.comp
    (Function.LeftInverse.injective (baseChange_retract (P b p hp ζ hζ).range
      (P b p hp ζ hζ).rangeRestrict (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ)))

theorem compactPrimitiveBettiInclusion_range (h : IsPrimitiveRoot ζ b.coverDegree) :
    (compactPrimitiveBettiInclusion b p hp ζ hζ).range =
      compactPeriodDeckEigenspace b p hp ζ hζ ζ ⊔ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ := by
  let P := P b p hp ζ hζ
  let e : Complexification ((V b p hp).rationalCohomology 1) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp :=
    bettiComplexificationEquiv (V b p hp) 1
  let i := P.range.subtype.baseChange ℂ
  let r := P.rangeRestrict.baseChange ℂ
  let J := compactPrimitiveBettiInclusion b p hp ζ hζ
  have hP : P.baseChange ℂ = i.comp r := LinearMap.baseChange_comp P.rangeRestrict P.range.subtype
  have hri := baseChange_retract P.range P.rangeRestrict (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ)
  rw [← compactPeriodRationalPrimitiveProjector_complex_range b p hp ζ hζ h]
  change J.range = ((e.conjAlgEquiv ℚ) (P.baseChange ℂ)).range
  rw [hP, LinearEquiv.conjAlgEquiv_apply]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨J u, ?_⟩
    change e (i (r (e.symm (e (i u))))) = e (i u)
    rw [e.symm_apply_apply, hri]
  · rintro ⟨u,rfl⟩
    exact ⟨r (e.symm u),rfl⟩

theorem compactPrimitiveBettiInclusion_deck (x : Complexification (P b p hp ζ hζ).range) :
    compactPrimitiveBettiInclusion b p hp ζ hζ ((D b p hp ζ hζ).baseChange ℂ x) =
      S b p hp ζ hζ (compactPrimitiveBettiInclusion b p hp ζ hζ x) := by
  let e := bettiComplexificationEquiv (V b p hp) 1
  let R := compactPeriodRationalDeck b p hp ζ hζ
  let i := (P b p hp ζ hζ).range.subtype
  let D := D b p hp ζ hζ
  have hi : i.comp D = R.comp i := rfl
  change e (i.baseChange ℂ (D.baseChange ℂ x)) = S b p hp ζ hζ (e (i.baseChange ℂ x))
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hi, LinearMap.baseChange_comp,
    LinearMap.comp_apply]
  exact complexification_pullback (V := V b p hp) (W := V b p hp)
    (compactPeriodDeckOver b p hp ζ hζ).hom 1 (i.baseChange ℂ x)

/-- The primitive deck field acts by the selected embedding on the
corresponding eigenspace of the original, compact Betti curve. -/
theorem compactPeriodPrimitiveDeckFieldAction_character {z : ℂ} (hz : IsPrimitiveRoot z b.coverDegree)
    (a : PrimitiveDeckField b) (x : Complexification (P b p hp ζ hζ).range)
    (hx : compactPrimitiveBettiInclusion b p hp ζ hζ x ∈ compactPeriodDeckEigenspace b p hp ζ hζ z) :
    (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a).baseChange ℂ x =
      primitiveDeckFieldEmbedding b z hz a • x := by
  let J := compactPrimitiveBettiInclusion b p hp ζ hζ
  let D := (D b p hp ζ hζ).baseChange ℂ
  have hχ : D x = z • x := by
    apply compactPrimitiveBettiInclusion_injective b p hp ζ hζ
    change J (D x) = J (z • x)
    rw [compactPrimitiveBettiInclusion_deck, map_smul]
    change S b p hp ζ hζ (J x) - z • J x = 0 at hx
    exact sub_eq_zero.mp hx
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [compactPeriodPrimitiveDeckFieldAction_mk]
  have hq : ((aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) q).baseChange ℂ) = aeval D q :=
    (aeval_algHom_apply (Module.End.baseChangeHom ℚ ℂ (P b p hp ζ hζ).range) _ q).symm
  rw [hq]
  change (aeval D q) x = q.eval₂ (algebraMap ℚ ℂ) z • x
  have hMap : (algebraMap ℂ (End ℂ (Complexification (P b p hp ζ hζ).range))).comp (algebraMap ℚ ℂ) =
      algebraMap ℚ (End ℂ (Complexification (P b p hp ζ hζ).range)) := by
    apply RingHom.ext
    intro r
    exact (IsScalarTower.algebraMap_apply ℚ ℂ (End ℂ (Complexification (P b p hp ζ hζ).range)) r).symm
  rw [Polynomial.aeval_eq_aeval_map hMap, ← Polynomial.eval_map]
  exact Module.End.aeval_apply_of_mem_apply_eq_smul hχ

#print axioms compactPrimitiveBettiInclusion_range
#print axioms compactPeriodPrimitiveDeckFieldAction_character

end

end MumfordUpstream.CyclicPeriodCompactCurve
