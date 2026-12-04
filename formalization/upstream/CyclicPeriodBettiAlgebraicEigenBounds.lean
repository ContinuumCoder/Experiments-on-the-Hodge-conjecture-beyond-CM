import MumfordUpstream.CyclicPeriodAlgebraicOneFormRank
import MumfordUpstream.CyclicPeriodClosedDeckAction
import MumfordUpstream.AlgebraicFirstFiltrationClassPullback
import MumfordUpstream.CyclicPeriodHodge
import MumfordUpstream.FiniteDeckEigenspaceLift
import OAI.AlgebraicGeometry.Comparison.Betti.Analytic.CohomologyNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ReferenceCongruence
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass

/-! Character bounds on the Betti image of the original algebraic
first filtration on either compact period curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Betti.Scheme
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
open MumfordUpstream.FiniteDeckEigenspaceLift

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial b p))]

local notation "X" => compactPeriodOver b p hp
local notation "E" => firstTruncationClosedRepresentatives X
local notation "B" => compactPeriodBettiH1 b p hp

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := (compactPeriodSmoothProjectivePresentation b p hp).smooth
local instance : MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable (compactPeriodVariety b p hp)

def closedPeriodToBetti : E →ₗ[ℂ] B :=
  (Smooth.ReferenceCongruence.bettiDownEquiv X 1).toLinearMap.comp
    ((Algebraic.Map.algebraicDeRhamBettiMap X 1).hom.comp (firstTruncationClosedClass X))

theorem closedPeriodToBetti_range : (closedPeriodToBetti b p hp).range =
    (OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66 X 1 1).map
      ((Smooth.ReferenceCongruence.bettiDownEquiv X 1).toLinearMap.comp
        (Algebraic.Map.algebraicDeRhamBettiMap X 1).hom) := by
  rw [closedPeriodToBetti, ← LinearMap.comp_assoc, LinearMap.range_comp, firstTruncationClosedClass_range]

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

local notation "g" => compactPeriodDeckOver b p hp ζ hζ
local notation "D" => periodClosedDeck b p hp ζ hζ
local notation "L" => closedPeriodToBetti b p hp
local notation "S" => (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom

private theorem closedPeriodToBetti_equivariant : (L).comp D = (S).comp L := by
  let f := (g).hom
  let : IsIso f.left := (compactPeriodDeck b p hp ζ hζ).isIso_hom
  let : IsOpenImmersion f.left := inferInstance
  apply LinearMap.ext
  intro s
  let a := firstTruncationClosedClass X s
  let down := Smooth.ReferenceCongruence.bettiDownEquiv X 1
  have hClass : firstTruncationClosedClass X (D s) = OpenForms.algebraicDeRhamPullback f 1 a := by
    simpa only [firstTruncationClosedClass_apply, a, f, periodClosedDeck, firstTruncationClosedPullback,
      LinearMap.coe_mk, AddHom.coe_mk] using
      (algebraicFirstFiltrationClass_pullback f s.val (firstTruncationClosedRepresentatives_closed X s)).symm
  have h := ConcreteCategory.congr_hom (Analytic.CohomologyNaturality.algebraicDeRhamBettiMap_naturality f 1) a
  change down ((Algebraic.Map.algebraicDeRhamBettiMap X 1) (firstTruncationClosedClass X (D s))) = _
  rw [hClass]
  exact congrArg down h

/-- The genuine deck eigenspace in the Betti image of the algebraic first filtration. -/
def compactAlgebraicBettiF1Eigen (c : ℂ) : Submodule ℂ B :=
  (L).range ⊓ ((S) - c • LinearMap.id).ker

private theorem compactAlgebraicBettiF1Eigen_finrank_le (hζprim : IsPrimitiveRoot ζ b.coverDegree)
    (c : ℂ) (hc : c ^ b.coverDegree = 1)
    [FiniteDimensional ℂ (algebraicPeriodOneFormEigenspace b p hp ζ hζprim c)] :
    Module.finrank ℂ (compactAlgebraicBettiF1Eigen b p hp ζ hζ c) ≤
      Module.finrank ℂ (algebraicPeriodOneFormEigenspace b p hp ζ hζprim c) := by
  let T := ((D) - c • LinearMap.id).ker
  let H := compactAlgebraicBettiF1Eigen b p hp ζ hζ c
  let A := algebraicPeriodOneFormEigenspace b p hp ζ hζprim c
  let e := firstTruncationGlobalSectionEquiv X
  let e' : E →ₗ[ℂ] AlgebraicPeriodOneForms b p hp := e.toLinearMap.comp (E).subtype
  have ht (t : T) : D t.val = c • t.val := sub_eq_zero.mp t.property
  have he (t : T) : e' t.val ∈ A := by
    have h := (periodClosedDeck_globalSection b p hp ζ hζ t.val).symm
    rw [ht, Submodule.coe_smul, map_smul] at h
    exact sub_eq_zero.mpr h
  let j : T →ₗ[ℂ] A := (e'.comp T.subtype).codRestrict A he
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hxy)
  let : FiniteDimensional ℂ T := FiniteDimensional.of_injective j hj
  have hf (t : T) : L t.val ∈ H := by
    refine ⟨⟨t.val,rfl⟩, sub_eq_zero.mpr ?_⟩
    have h := LinearMap.congr_fun (closedPeriodToBetti_equivariant b p hp ζ hζ) t.val
    change L (D t.val) = S (L t.val) at h
    rw [ht, map_smul] at h
    exact h.symm
  let r : T →ₗ[ℂ] H := ((L).comp T.subtype).codRestrict H hf
  have hr : Function.Surjective r := by
    intro x
    have hx : S x.val = c • x.val := sub_eq_zero.mp x.property.2
    obtain ⟨v,hv,hvx⟩ := exists_lift_eigen L D S b.coverDegree b.coverDegree_ne_zero
      (periodClosedDeck_order b p hp ζ hζ) (closedPeriodToBetti_equivariant b p hp ζ hζ)
      c hc x.property.1 hx
    exact ⟨⟨v,sub_eq_zero.mpr hv⟩,Subtype.ext hvx⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hr).trans (LinearMap.finrank_le_finrank_of_injective hj)

/-- The compact Betti image of the actual algebraic first filtration has
primitive character dimensions at most one and five. -/
theorem compactAlgebraicBettiF1Eigen_primitive_rank_bounds (hζprim : IsPrimitiveRoot ζ b.coverDegree) :
    Module.finrank ℂ (compactAlgebraicBettiF1Eigen b p hp ζ hζ (ζ ^ (b.coverDegree - 1))) ≤ 1 ∧
    Module.finrank ℂ (compactAlgebraicBettiF1Eigen b p hp ζ hζ ζ) ≤ 5 := by
  obtain ⟨hf, hg⟩ := algebraicPeriodOneFormEigenspace_primitive_finite b p hp ζ hζprim
  obtain ⟨h₁,h₅⟩ := algebraicPeriodOneFormEigenspace_primitive_rank_bounds b p hp ζ hζprim
  have hPow : (ζ ^ (b.coverDegree - 1)) ^ b.coverDegree = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  exact ⟨(compactAlgebraicBettiF1Eigen_finrank_le b p hp ζ hζ hζprim _ hPow).trans h₁,
    (compactAlgebraicBettiF1Eigen_finrank_le b p hp ζ hζ hζprim _ hζ).trans h₅⟩

#print axioms closedPeriodToBetti_range
#print axioms compactAlgebraicBettiF1Eigen_primitive_rank_bounds

end

end MumfordUpstream.CyclicPeriodCompactCurve
