import MumfordUpstream.CubicMovingFilteredOddKernel
import MumfordUpstream.CubicMovingComplexPointKernel
import MumfordUpstream.CubicCompactInteriorFiltration

/-! The ordinary point-kernel calculation detects every native odd
intersection class whose complement lift lies in the fourth filtered term. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open MumfordUpstream.HodgeFiltrationVariation
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Membership of the normalized odd intersection class in the actual
degree-four filtered image forces the class to vanish. -/
theorem movingOddIH4_eq_zero_of_filtered_lift (c : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients c.val.rows c.val.2) = movingMarks c.val)
    (v : cubicFamilyOddIH4 c.val)
    (hLift : movingOddIH4ToComplement c.val hJ v ∈ (movingPointIdealFilteredBettiMap c.val hJ).hom.range) :
    v = 0 := by
  have h₀ := movingPointIdealFilteredBettiMap_odd_pointKernel_zero c hJ _ hLift
    (movingOddIH4ToComplement_sign c.val hJ v) (fun j => by
      rw [movingOddIH4ToComplement_connecting]
      exact movingComplexIH4ToRelative_germ_zero c.val hJ v.val j)
  have h₁ := movingOddIH4ToComplement_connecting c.val hJ v
  rw [h₀,map_zero] at h₁
  apply Subtype.ext
  apply movingComplexIH4ToRelative_injective c.val hJ
  exact h₁.symm.trans (map_zero _).symm

#print axioms movingOddIH4_eq_zero_of_filtered_lift

/-- The normalized filtered lift implies Tate type for the entire native
odd intersection group on its equivariant projective realization. -/
theorem movingCubicNativeOddTate_of_filtered_lift (c : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients c.val.rows c.val.2) = movingMarks c.val)
    (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver c.val hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] (d : W.toOver ⟶ W.toOver)
    (hd : u ≫ d = movingCubicRegularAlgebraicSign c.val hJ ≫ u)
    {G : Pure (cubicFamilyIntersectionCohomology c.val 4) 4}
    (hG : CubicInteriorHodgeRealization c.val hJ W u G)
    (hLift : ∀ v : cubicFamilyOddIH4 c.val, v.val ∈ pureFiltration G 3 →
      movingOddIH4ToComplement c.val hJ v ∈ (movingPointIdealFilteredBettiMap c.val hJ).hom.range) :
    CubicNativeOddTate c.val := by
  apply cubicNativeOddTate_of_oddF3_zero c.val hJ W hW u d hd hG
  apply le_antisymm _ bot_le
  intro v hv
  have hz := movingOddIH4_eq_zero_of_filtered_lift c hJ ⟨v,hv.2⟩ (hLift ⟨v,hv.2⟩ hv.1)
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val hz)

#print axioms movingCubicNativeOddTate_of_filtered_lift

end
end MumfordUpstream.CubicAmbientTopology
