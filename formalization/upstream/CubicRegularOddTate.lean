import MumfordUpstream.CubicOddInteriorHodgeLifts
import MumfordUpstream.OddInteriorAnnihilator
import MumfordUpstream.OddInteriorHodgeLift
import MumfordUpstream.ProjectiveMiddleHodgeOrthogonality
import MumfordUpstream.FourfoldBoundaryHodgeKernel
import MumfordUpstream.PureOddRestrictionKernel
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! The odd quotient of the compact resolution is Tate by testing
against compactly supported classes of the actual regular cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive fourfold_openRestriction_stableHodgeKernel)
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.InteriorAnnihilatorComplexification
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private abbrev H₄ (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev B (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := movingCubicRegularOver q hJ
private abbrev t := movingCubicRegularAlgebraicSign q hJ

/-- Odd Tate lifting follows from the compact Hodge representatives of
the odd intrinsic group and the off-diagonal Hodge–Riemann relation. -/
theorem cubicRegularOddRestrictionTate_of_oddIHRestriction (W : Variety) (hW : W.complexDimension = 4)
    (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left] [Nonempty (U q hJ).left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _) (hs : u ≫ d = t q hJ ≫ u)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hType : ∀ x, cubicFamilyIH4Sign q x = -x →
      (cubicIH4ToAlgebraicRegularBetti q hJ).hom x ∈ (W.rationalHodgeClasses 2).map (res u))
    (P : PurePolarization (H₄ W))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      LinearMap.BilinForm.baseChange ℂ (B W hW) x (conjugate (W.rationalCohomology 4) x) ≠ 0) :
    (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (res d) (res u)) = ⊤ := by
  let s := res d
  let r := res u
  let F := oddRestrictionQuotient s r
  let E := (projectiveOpenInteriorExtension W u 4).hom.range
  let e := (rationalOddPart s).comp E.subtype
  let V := W.rationalCohomology 4
  let : FiniteDimensional ℚ V := integralProjective_cohomology_finite W 4
  have hFor : Function.Surjective F := by
    rintro ⟨x,a,ha⟩
    exact ⟨a,Subtype.ext ha⟩
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  obtain ⟨hAnn,hDual⟩ := oddRestriction_complex_annihilators _ hSym hND E s r
    (projectiveMiddlePairing_involution_adjoint W hW d hd)
    (projectiveOpenInteriorExtension_orthogonal W u hW)
  have hK := stableKernel_oddRestrictionQuotient (H₄ W) s r
    (fun i => projectiveBettiPure_pullback_piece d 4 (by decide) i.1 i.2)
    (fourfold_openRestriction_stableHodgeKernel loc W hW u)
  have hLift (a : E) : ∃ c ∈ (H₄ W).hodgeClasses 2, F c = F (e a) := by
    rw [projectiveBettiPure_hodgeClasses_two]
    exact cubicInteriorOdd_hodgeLift_of_oddIHRestriction q hJ W u d hd hs hType a
  rw [← projectiveBettiPure_hodgeClasses_two W]
  exact map_hodgeClasses_eq_top_of_interiorTests (H₄ W) P F e hFor _ hAnn hDual
    (projectiveMiddlePairing_projector_adjoint W hW) hOff hK hLift

theorem cubicRegularOddRestrictionTate_of_polarization (W : Variety) (hW : W.complexDimension = 4)
    (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left] [Nonempty (U q hJ).left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _) (hs : u ≫ d = t q hJ ≫ u)
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hZ : IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left)
    (hType : ∀ x, cubicFamilyIH4Sign q x = -x → x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2)
    (P : PurePolarization (H₄ W))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      LinearMap.BilinForm.baseChange ℂ (B W hW) x (conjugate (W.rationalCohomology 4) x) ≠ 0) :
    (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (res d) (res u)) = ⊤ :=
  cubicRegularOddRestrictionTate_of_oddIHRestriction q hJ W hW u d hd hs loc
    (fun x hx => cubicSaitoHodgeClass_mem_compactRestriction q hJ W hW u H saito hZ x (hType x hx)) P hOff

#print axioms cubicRegularOddRestrictionTate_of_oddIHRestriction
#print axioms cubicRegularOddRestrictionTate_of_polarization

end
end MumfordUpstream.CubicAmbientTopology
