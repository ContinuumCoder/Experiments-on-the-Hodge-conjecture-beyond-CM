import MumfordUpstream.CubicMovingPoleBettiRepresentative
import MumfordUpstream.CubicMovingAmbientClassNormalization

/-! The two marked ordinary relative germs detect the anti-invariant
degree-four filtered image on every certified moving cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := ambientTop
private abbrev U (q : CubicPlaneParameter) := movingCubicComplement q
private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q

/-- The native degree-four filtered image contains an anti-invariant
ordinary class in the two-point relative kernel only if it is zero. -/
theorem movingPointIdealFilteredBettiMap_odd_pointKernel_zero (c : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients c.val.rows c.val.2) = movingMarks c.val)
    (b : Basic.singularCohomology C (TopCat.of ↥(U c.val)) 5)
    (hb : b ∈ (movingPointIdealFilteredBettiMap c.val hJ).hom.range)
    (hOdd : movingComplementBettiSign c.val b = -b)
    (hg : ∀ j, movingAmbientRelativePointGerm c.val j (relativeCohomologyConnecting C X (U c.val : Set X) 5 b) = 0) :
    b = 0 := by
  let q := c.val
  obtain ⟨v,hv⟩ := hb
  let e := movingPoleHypercohomologyIso q hJ
  let f := movingPoleGlobalSectionsIso q 5 2 (movingMarks q)
  let w : poleSubmodule (A q) 5 2 (movingMarks q) ⊤ := f.hom (e.inv v)
  have hRep := movingPoleBetti_eq_integration q hJ w
  have hInt : movingComplementTopIntegral q w.val = b := by
    rw [movingIntegratedDoublePoleClass_eq_topIntegral] at hRep
    have he : e.hom (f.inv w) = v := by
      change e.hom (f.inv (f.hom (e.inv v))) = v
      rw [Iso.hom_inv_id_apply,Iso.inv_hom_id_apply]
    exact hRep.symm.trans ((congrArg (movingPointIdealFilteredBettiMap q hJ) he).trans hv)
  let w' := movingOddPolePart q w
  have hInt' : movingComplementTopIntegral q w'.val = b := by
    change movingComplementTopIntegral q ((2 : ℂ)⁻¹ • (w.val - movingGlobalComplementSign q 5 w.val)) = b
    rw [map_smul,map_sub,movingComplementTopIntegral_sign,hInt,hOdd,sub_neg_eq_add,← two_smul ℂ]
    rw [smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
  have hZero : w'.val = 0 := movingOddDoublePole_eq_zero_of_ordinary_germs_zero c w'.val w'.property
    (movingOddPolePart_odd q w) (fun j => by
      rw [movingAmbientHolomorphicTopClass_eq_connecting,hInt']
      exact hg j)
  exact hInt'.symm.trans ((congrArg (movingComplementTopIntegral q) hZero).trans (map_zero _))

#print axioms movingPointIdealFilteredBettiMap_odd_pointKernel_zero

end
end MumfordUpstream.CubicAmbientTopology
