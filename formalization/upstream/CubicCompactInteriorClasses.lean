import MumfordUpstream.CubicCompactInteriorPure
import MumfordUpstream.CubicOddInteriorHodgeLifts

/-! Rational classes in the intrinsic interior Hodge realization. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.CompactWeightFourQuotient MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))
  (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver)

private abbrev J := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
private abbrev r := (schemeBettiMap Q 4 u).hom

/-- Restriction of a rational intersection class is projectively of
type `(2,2)` exactly when the class has that type in the native realization,
provided the compact model has rational Hodge lifts. -/
theorem cubicInteriorHodgeRealization_hodgeClass_iff
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (hG : CubicInteriorHodgeRealization q hJ W u G)
    (hLift : (G.hodgeClasses 2).map (J q hJ) ≤ (W.rationalHodgeClasses 2).map (r q hJ W u))
    (a : cubicFamilyIntersectionCohomology q 4) :
    a ∈ G.hodgeClasses 2 ↔ J q hJ a ∈ (W.rationalHodgeClasses 2).map (r q hJ W u) := by
  constructor
  · intro ha
    exact hLift ⟨a,ha,rfl⟩
  · rintro ⟨x,hx,hxa⟩
    let f := r q hJ W u
    let j := J q hJ
    have hx' : x ∈ (compactPureFour W).hodgeClasses 2 := by
      rw [projectiveBettiPure_hodgeClasses_two]
      exact hx
    have hxa' : f.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] x) = j.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] a) := by
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,hxa]
    have ha : j.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] a) ∈ (G.piece 2 2).map (j.baseChange ℂ) := by
      rw [hG (2,2)]
      refine ⟨⟨(1 : ℂ) ⊗ₜ[ℚ] x,hx',hxa'⟩,LinearMap.mem_range_self _ _⟩
    obtain ⟨b,hb,hba⟩ := ha
    let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
    let : Module.Flat ℚ ℂ := Module.Flat.of_free
    have hi : Function.Injective (j.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap _
        (cubicIH4ToAlgebraicRegularBetti_injective q hJ)
    change (1 : ℂ) ⊗ₜ[ℚ] a ∈ G.piece 2 2
    exact hi hba ▸ hb

/-- The comparison with the abstract intersection-Hodge readout has
exactly the remaining content of identifying its rational diagonal classes
on the native pure interior image. -/
theorem cubicSaitoCompactRestriction_iff_nativeHodgeClasses [IsOpenImmersion u.left]
    (H : AbsoluteIntersectionHodgeReadout)
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (hG : CubicInteriorHodgeRealization q hJ W u G)
    (hLift : (G.hodgeClasses 2).map (J q hJ) ≤ (W.rationalHodgeClasses 2).map (r q hJ W u)) :
    (r q hJ W u).range ⊓ ((cubicFamilyHodgeOfSaito H q).hodgeClasses 2).map (J q hJ) ≤
      (W.rationalHodgeClasses 2).map (r q hJ W u) ↔
    (cubicFamilyHodgeOfSaito H q).hodgeClasses 2 ≤ G.hodgeClasses 2 := by
  have hI : (J q hJ).range ≤ (r q hJ W u).range := by
    rw [cubicIH4ToAlgebraicRegularBetti_range_eq_compactInterior q hJ W u]
    exact (Submodule.map_mono le_top).trans_eq (Submodule.map_top _)
  constructor
  · intro hc a ha
    exact (cubicInteriorHodgeRealization_hodgeClass_iff q hJ W u hG hLift a).mpr
      (hc ⟨hI (LinearMap.mem_range_self _ _),⟨a,ha,rfl⟩⟩)
  · intro hc x hx
    obtain ⟨a,ha,rfl⟩ := hx.2
    exact hLift ⟨a,hc ha,rfl⟩

#print axioms cubicInteriorHodgeRealization_hodgeClass_iff
#print axioms cubicSaitoCompactRestriction_iff_nativeHodgeClasses

end
end MumfordUpstream.CubicAmbientTopology
