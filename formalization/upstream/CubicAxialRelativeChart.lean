import MumfordUpstream.CubicAxialSmoothPoint
import MumfordUpstream.CubicBranchRegularSubmersion

/-! A relative analytic coordinate chart around the common smooth point
of the certified cubics. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRelativePurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev E := cubicAxialPatch → ℂ
private abbrev A (q : CubicBranchParameter) (t : ℂ) :=
  coefficients (branchLineFromWitness q t).rows (branchLineFromWitness q t).gamma

/-- Around the fixed axial point, the certified cubic family is cut out
by a single coordinate. The remaining coordinates are literally the
original base and the other dehomogenized variables. -/
theorem branchLine_has_axialRelativeChart {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (s : S) :
    ∃ U : OpenPartialHomeomorph (ℂ × E) (ℂ × E),
      (s.val,0) ∈ U.source ∧ U (s.val,0) = (s.val,0) ∧
      AnalyticAt ℂ (U : ℂ × E → ℂ × E) (s.val,0) ∧
      AnalyticAt ℂ (U.symm : ℂ × E → ℂ × E) (s.val,0) ∧
      ∀ (t : S) (y : E), (U (t.val,y)).1 = t.val ∧
        (∀ j ≠ cubicAxialE, (U (t.val,y)).2 j = y j) ∧
        ((U (t.val,y)).2 cubicAxialE = 0 ↔
          projectivePatchMap false 4 y ∈ cubicAnalyticLocus (A q t.val)) := by
  obtain ⟨F,hF⟩ := branchLine_has_joint_analytic_projective_equations q hGood
  let G := F false 4
  let L := fderiv ℂ (fun y : E => G (s.val,y)) 0
  have hA : AnalyticAt ℂ G (s.val,0) := (hF false 4 s 0).1
  have hD : HasStrictFDerivAt (fun y : E => G (s.val,y)) L 0 :=
    (hA.comp ((analyticAt_const (v := s.val)).prod analyticAt_id)).hasStrictFDerivAt
  have hE : L (Pi.single cubicAxialE 1) = 1 := by
    change fderiv ℂ (fun y : E => G (s.val,y)) 0 (Pi.single cubicAxialE 1) = 1
    rw [show (fun y : E => G (s.val,y)) = _ from funext (fun y => (hF false 4 s y).2)]
    exact cubicAxial_e_fderiv (A q s.val)
  have hNE : L (Pi.single cubicAxialE 1) ≠ 0 := by rw [hE]; exact one_ne_zero
  obtain ⟨U,hU,hMap,hFor,hInv⟩ := exists_relativeRegularLevelChart_replaceCoordinate G s.val 0
    cubicAxialE hA hD hNE
  have hZ : G (s.val,0) = 0 := (hF false 4 s 0).2.trans
    ((projectivePatchMap_mem_cubicAnalyticLocus_iff (A q s.val) false 4 0).mp
      (cubicAxialSmoothPoint_mem (A q s.val)))
  have hFix : U (s.val,0) = (s.val,0) := by
    rw [hMap]
    change (s.val,replaceCoordinate cubicAxialE (fun y => G (s.val,y)) (0 : E)) = (s.val,0)
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j = cubicAxialE <;> simp [replaceCoordinate,hj,hZ]
  refine ⟨U,hU,hFix,hFor,hFix ▸ hInv,?_⟩
  intro t y
  rw [hMap]
  refine ⟨rfl,fun j hj => ?_,?_⟩
  · simp [replaceCoordinate,hj]
  · simp only [replaceCoordinate,ite_true]
    change F false 4 (t.val,y) = 0 ↔ _
    rw [(hF false 4 t y).2]
    exact (projectivePatchMap_mem_cubicAnalyticLocus_iff (A q t.val) false 4 y).symm

#print axioms branchLine_has_axialRelativeChart

end
end MumfordUpstream.CubicAmbientTopology
