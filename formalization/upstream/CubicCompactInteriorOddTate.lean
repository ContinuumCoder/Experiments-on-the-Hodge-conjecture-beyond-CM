import MumfordUpstream.CubicNativeOddTate
import MumfordUpstream.CubicRegularOddTate

/-! The native interior Hodge type suffices for odd projective restriction. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford (oddRestrictionQuotient)
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H₄ (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev B (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

/-- A Tate negative part of the native interior realization gives the
projective odd restriction quotient on an equivariant model. -/
theorem cubicRegularOddRestrictionTate_of_nativeInterior (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] [Nonempty (movingCubicRegularOver q hJ).left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _)
    (hs : u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (hType : ∀ G : Pure (cubicFamilyIntersectionCohomology q 4) 4,
      CubicInteriorHodgeRealization q hJ W u G →
      ∀ x, cubicFamilyIH4Sign q x = -x → x ∈ G.hodgeClasses 2)
    (P : PurePolarization (H₄ W))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      (B W hW).baseChange ℂ x (conjugate (W.rationalCohomology 4) x) ≠ 0) :
    (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤ := by
  obtain ⟨G,hG,hLift⟩ := exists_cubicCompactInteriorPure q hJ loc W hW u P
  refine cubicRegularOddRestrictionTate_of_oddIHRestriction q hJ W hW u d hd hs loc ?_ P hOff
  intro x hx
  exact hLift ⟨x,hType G hG x hx,rfl⟩

#print axioms cubicRegularOddRestrictionTate_of_nativeInterior

end
end MumfordUpstream.CubicAmbientTopology
