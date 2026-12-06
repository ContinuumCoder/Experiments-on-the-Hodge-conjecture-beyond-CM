import MumfordUpstream.SurfaceSupportDegreeDetection
import MumfordUpstream.ProjectiveSmoothFibreBettiBound

/-! A compact test family that covers the generic point of a surface
support on a fibre detects its pairing on that fibre. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B := Over.mk (ProjectiveLine.structureMap ℂ)
local instance : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))

/-- The actual scalar-fibre map covers a point as soon as the map of
total schemes covers its image in the total space. -/
theorem complexFibreMap_mem_range_of_total {W R : Variety} (f : W.toOver ⟶ B)
    (a : R.toOver ⟶ W.toOver) (s : schemeComplexPoints B)
    (z : (actualComplexFibre f s).left)
    (hz : (complexFibreProjection f s).left z ∈ Set.range a.left) :
    z ∈ Set.range (complexFibreMap f s a).left := by
  let j := complexFibreProjection f s
  let b := a ≫ f
  let k := complexFibreProjection b s
  obtain ⟨y,hy⟩ := hz
  have hyB : b.left y ∈ Set.range s.left := by
    let e := pullback.snd f.left s.left
    refine ⟨e z,?_⟩
    have h := congrArg (fun q : (actualComplexFibre f s).left ⟶ B.left => q z)
      (pullback.condition (f := f.left) (g := s.left))
    change f.left (j.left z) = s.left (e z) at h
    change s.left (e z) = f.left (a.left y)
    rw [hy]
    exact h.symm
  have hR : y ∈ Set.range k.left := by
    change y ∈ Set.range (pullback.fst b.left s.left)
    rwa [Scheme.Pullback.range_fst]
  obtain ⟨x,hx⟩ := hR
  let _ : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let _ : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (pullback.fst f.left s.left))
  refine ⟨x,j.left.isClosedEmbedding.injective ?_⟩
  have h := congrArg (fun q : actualComplexFibre b s ⟶ W.toOver => q.left x)
    (complexFibreMap_projection f s a)
  change j.left ((complexFibreMap f s a).left x) = a.left (k.left x) at h
  exact h.trans ((congrArg a.left hx).trans hy)

/-- Pairing on a fourfold fibre is detected by pullback to any smooth
projective test fibre covering the generic point of the surface support. -/
theorem fibre_pairing_surfaceSupport_zero_of_totalRange {W R F : Variety}
    (f : W.toOver ⟶ B) (a : R.toOver ⟶ W.toOver) (hf : IsDominant (a ≫ f).left)
    (hR : R.complexDimension = 3) (s : schemeComplexPoints B)
    (hS : Smooth (actualComplexFibre (a ≫ f) s).hom) (hF : F.complexDimension = 4)
    (e : F.toOver ≅ actualComplexFibre f s) (Z : DimensionCycleSupport F 2)
    (hPoint : ((e.hom ≫ complexFibreProjection f s).left Z.genericPoint) ∈ Set.range a.left)
    (u : F.rationalCohomology 4)
    (hZero : schemeBettiMap Q 4 (complexFibreMap f s a ≫ e.inv) u = 0) :
    pairing F 4 4 (by omega) Z.rationalCycleClass u = 0 := by
  let T := actualComplexFibre (a ≫ f) s
  let P := smoothScalarFibrePresentation R (a ≫ f) s hS
  let m := complexFibreMap f s a ≫ e.inv
  have hη : (e.hom.left Z.genericPoint) ∈ Set.range (complexFibreMap f s a).left :=
    complexFibreMap_mem_range_of_total f a s _ hPoint
  obtain ⟨x,hx⟩ := hη
  have hM : m.left x = Z.genericPoint := by
    change e.inv.left ((complexFibreMap f s a).left x) = _
    rw [hx]
    exact congrArg (fun q : F.toOver ⟶ F.toOver => q.left Z.genericPoint) e.hom_inv_id
  let C : irreducibleComponents P.carrier :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hIn : x ∈ Set.range (P.componentInclusion C) :=
    (P.componentInclusion_range C).symm ▸ mem_irreducibleComponent
  let g : (P.componentVariety C).toOver ⟶ F.toOver := P.componentInclusionOver C ≫ m
  have hPt : Z.genericPoint ∈ Set.range g.left := by
    obtain ⟨y,hy⟩ := hIn
    exact ⟨y,(congrArg m.left hy).trans hM⟩
  have hC := smoothScalarFibre_component_dimension R (a ≫ f) hf s hS C
  change (P.componentVariety C).complexDimension + 1 = R.complexDimension at hC
  rw [hR] at hC
  have hdim : (P.componentVariety C).complexDimension = 2 := Nat.add_right_cancel hC
  have hz : pullback g 4 u = 0 := by
    have he := ConcreteCategory.congr_hom
      ((schemeBettiFunctor Q 4).map_comp m.op (P.componentInclusionOver C).op) u
    let inc := schemeBettiMap Q 4 (P.componentInclusionOver C)
    change pullback g 4 u = inc (schemeBettiMap Q 4 m u) at he
    exact he.trans ((congrArg inc.hom hZero).trans (map_zero inc.hom))
  exact pairing_surfaceSupport_eq_zero_of_genericPoint_in_range _ F hdim hF Z g
    (projectiveMap_isProper g) hPt u hz

#print axioms complexFibreMap_mem_range_of_total
#print axioms fibre_pairing_surfaceSupport_zero_of_totalRange

end
end MumfordUpstream.PrincipalCurveFibre
