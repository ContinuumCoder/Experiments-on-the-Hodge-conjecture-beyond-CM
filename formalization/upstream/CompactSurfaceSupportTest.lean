import MumfordUpstream.ProjectiveResolutionDimension
import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution

/-! Resolve a codimension-two support in a compact fivefold to obtain
an actual projective threefold test with surjective complex-point map. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.ProjectiveResolutionDimension
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

/-- Every codimension-two support in a projective fivefold has a
threefold resolution whose actual complex points cover the support. -/
theorem exists_compactSurfaceSupportTest (resolve : ResolutionInput) {M : Variety}
    (hM : M.complexDimension = 5) (D : DimensionCycleSupport M 2) :
    ∃ (R : Variety) (r : R.toOver ⟶ (Over.mk D.structureMap : CS)) (f : R.toOver ⟶ M.toOver),
      R.complexDimension = 3 ∧ IsProper r.left ∧ IsProper f.left ∧
      r.left ≫ D.inclusion = f.left ∧
      f.left (genericPoint R.carrier) = D.genericPoint ∧
      Function.Surjective r.left ∧
      Function.Surjective (schemeComplexPoints.map r) := by
  obtain ⟨R,f,hf,⟨π,hπ,hBase,hProper,e,he⟩,hDim⟩ := cycleSupport_has_resolution resolve D
  let r : R.toOver ⟶ (Over.mk D.structureMap : CS) := Over.homMk π hBase
  let _ : IsProper r.left := hProper
  have hR : R.complexDimension = 3 := by omega
  have hSurj : Function.Surjective (schemeComplexPoints.map r) :=
    schemeComplexPoints_map_surjective_of_properPartialIso r e he
  have hScheme : Function.Surjective r.left := by
    have hDense : Dense (Set.range r.left) := e.dense_target.mono (by
      intro z hz
      let y : e.target := ⟨z,hz⟩
      refine ⟨e.source.ι (e.iso.inv y),?_⟩
      change (e.source.ι ≫ r.left) (e.iso.inv y) = z
      rw [show e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι from he]
      exact congrArg (fun q : e.target.toScheme ⟶ e.target.toScheme => e.target.ι (q y)) e.iso.inv_hom_id)
    have hClosed : IsClosed (Set.range r.left) := by
      simpa only [Set.image_univ] using r.left.isClosedMap Set.univ isClosed_univ
    exact Set.range_eq_univ.mp (hClosed.closure_eq.symm.trans hDense.closure_eq)
  have hη := Cycles.Functoriality.BirationalDegree.Construction.genericPoint_of_partialIso π e he
  have hF : f.left (genericPoint R.carrier) = D.genericPoint := by
    rw [← hπ]
    exact (congrArg D.inclusion hη).trans D.inclusion_genericPoint
  exact ⟨R,r,f,hR,hProper,hf,hπ,hF,hScheme,hSurj⟩

#print axioms exists_compactSurfaceSupportTest

end
end Mumford.Betti
