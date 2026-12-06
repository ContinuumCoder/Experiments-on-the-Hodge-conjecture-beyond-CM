import MumfordUpstream.GaussianEquivariantSNCBoundary
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeClosed

/-! Smooth projective presentations of the actual closed strata of a
simple normal crossings boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.intersectionIdeal (s : Finset (Fin D.count)) :=
  divisorIntersectionIdeal D.component D.inclusion s

theorem CompactSNCBoundary.intersectionIdeal_mono : Monotone D.intersectionIdeal := by
  intro s t h
  unfold CompactSNCBoundary.intersectionIdeal divisorIntersectionIdeal
  exact iSup_le fun a => le_iSup (fun b : {b // b ∈ t} => (D.inclusion b.1).left.ker) ⟨a.1,h a.2⟩

private theorem intersection_smooth (s : Finset (Fin D.count)) (hs : s.Nonempty) :
    Smooth ((D.intersectionIdeal s).subschemeι ≫ W.structureMap) := by
  let I := D.intersectionIdeal s
  let A := D.intersections s hs
  let f := I.subschemeι ≫ W.structureMap
  let C : I.subscheme.OpenCover := Scheme.Cover.mkOfCovers (Fin A.count)
    (fun a => (A.piece a).carrier) A.inclusion (fun x => by
      have h : x ∈ ⋃ a, range (A.inclusion a) := by rw [A.cover]; trivial
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact ⟨a,ha⟩) A.openInclusion
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (f := f) C).mpr
  intro a
  let i : Fin A.count := a
  change Smooth (A.inclusion i ≫ (I.subschemeι ≫ W.structureMap))
  exact (A.overBase i).symm ▸ inferInstanceAs (Smooth (A.piece i).structureMap)

/-- The entire intersection, including every connected component, has
the closed projective embedding inherited from the ambient variety. -/
def CompactSNCBoundary.intersectionPresentation (s : Finset (Fin D.count)) (hs : s.Nonempty) :
    SmoothProjectivePresentation where
  carrier := (D.intersectionIdeal s).subscheme
  structureMap := (D.intersectionIdeal s).subschemeι ≫ W.structureMap
  projective := {
    ambientDimension := W.presentation.projective.ambientDimension
    embedding := (D.intersectionIdeal s).subschemeι ≫ W.presentation.projective.embedding
    closedImmersion := inferInstance
    over_base := by rw [Category.assoc, W.presentation.projective.over_base] }
  smooth := intersection_smooth D s hs

def CompactSNCBoundary.intersectionToAmbient (s : Finset (Fin D.count)) (hs : s.Nonempty) :
    (D.intersectionPresentation s hs).toOver ⟶ W.toOver :=
  Over.homMk (D.intersectionIdeal s).subschemeι rfl

/-- Reverse inclusion of index sets induces the map of closed strata over
the original projective variety. -/
def CompactSNCBoundary.intersectionFace {s t : Finset (Fin D.count)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) :
    (D.intersectionPresentation t ht).toOver ⟶ (D.intersectionPresentation s hs).toOver := by
  let a := (D.intersectionIdeal t).subschemeMap (D.intersectionIdeal s) (𝟙 W.carrier) (by
    rw [Scheme.IdealSheafData.map_id]
    exact D.intersectionIdeal_mono h)
  refine Over.homMk a ?_
  change a ≫ (D.intersectionIdeal s).subschemeι ≫ W.structureMap = _
  rw [← Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Category.comp_id]
  rfl

theorem CompactSNCBoundary.intersectionFace_toAmbient {s t : Finset (Fin D.count)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) :
    D.intersectionFace hs ht h ≫ D.intersectionToAmbient s hs = D.intersectionToAmbient t ht := by
  apply Over.OverMorphism.ext
  change _ ≫ (D.intersectionIdeal s).subschemeι = _
  rw [CompactSNCBoundary.intersectionFace]
  simp [CompactSNCBoundary.intersectionToAmbient]

private theorem mem_points_range_iff_ker_le {S T : CS} (f : S ⟶ T) [IsClosedImmersion f.left]
    (x : schemeComplexPoints T) : x ∈ range (schemeComplexPoints.map f) ↔ f.left.ker ≤ x.left.ker := by
  constructor
  · rintro ⟨y,rfl⟩
    exact Scheme.Hom.le_ker_comp y.left f.left
  · intro h
    let u := IsClosedImmersion.lift f.left x.left h
    have hu : u ≫ f.left = x.left := IsClosedImmersion.lift_fac _ _ _
    let y : schemeComplexPoints S := Over.homMk u (by rw [← f.w, ← Category.assoc, hu]; exact x.w)
    exact ⟨y, Over.OverMorphism.ext hu⟩

def CompactSNCBoundary.analyticIntersection (s : Finset (Fin D.count)) : Set W.analyticSpace :=
  ⋂ a : {a // a ∈ s}, range (schemeComplexPoints.map (D.inclusion a.1))

/-- Analytification of the scheme-theoretic intersection is exactly the
intersection of the closed analytic strata. -/
theorem CompactSNCBoundary.intersectionPoints_range (s : Finset (Fin D.count)) (hs : s.Nonempty) :
    range (schemeComplexPoints.map (D.intersectionToAmbient s hs)) = D.analyticIntersection s := by
  let f := D.intersectionToAmbient s hs
  let : IsClosedImmersion f.left := inferInstanceAs (IsClosedImmersion (D.intersectionIdeal s).subschemeι)
  have (a : Fin D.count) : IsClosedImmersion (D.inclusion a).left := D.closedInclusion a
  ext x
  change x ∈ range (schemeComplexPoints.map f) ↔ x ∈ D.analyticIntersection s
  rw [mem_points_range_iff_ker_le, CompactSNCBoundary.analyticIntersection, mem_iInter]
  change (D.intersectionIdeal s).subschemeι.ker ≤ x.left.ker ↔ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  change (⨆ a : {a // a ∈ s}, (D.inclusion a.1).left.ker) ≤ x.left.ker ↔ _
  rw [iSup_le_iff]
  exact forall_congr' fun a => (mem_points_range_iff_ker_le (D.inclusion a.1) x).symm

def CompactSNCBoundary.intersectionPointsHomeomorph (s : Finset (Fin D.count)) (hs : s.Nonempty) :
    schemeComplexPoints (D.intersectionPresentation s hs).toOver ≃ₜ D.analyticIntersection s := by
  let f := D.intersectionToAmbient s hs
  let : IsClosedImmersion f.left := inferInstanceAs (IsClosedImmersion (D.intersectionIdeal s).subschemeι)
  exact (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion f).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (D.intersectionPoints_range s hs))

#print axioms CompactSNCBoundary.intersectionPresentation
#print axioms CompactSNCBoundary.intersectionFace_toAmbient
#print axioms CompactSNCBoundary.intersectionPointsHomeomorph

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
