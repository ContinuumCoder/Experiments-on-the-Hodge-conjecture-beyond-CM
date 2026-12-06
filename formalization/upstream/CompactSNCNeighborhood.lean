import MumfordUpstream.GaussianEquivariantSNCBoundary

/-! Affine neighborhoods adapted to the boundary components through a
point and to the component of their scheme-theoretic intersection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {A : CS} {W : Variety} {i : A ⟶ W.toOver} (D : CompactSNCBoundary W i)

/-- Boundary components whose closed images contain the chosen point. -/
def CompactSNCBoundary.activeAt (x : W.carrier) : Finset (Fin D.count) := by
  classical
  exact Finset.univ.filter (fun a => x ∈ range (D.inclusion a).left)

@[simp]
theorem CompactSNCBoundary.mem_activeAt (x : W.carrier) (a : Fin D.count) :
    a ∈ D.activeAt x ↔ x ∈ range (D.inclusion a).left := by
  classical
  simp [CompactSNCBoundary.activeAt]

theorem CompactSNCBoundary.range_intersection (s : Finset (Fin D.count)) :
    range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι =
      ⋂ a : {a // a ∈ s}, range (D.inclusion a.1).left := by
  have h (a : Fin D.count) :
      ((D.inclusion a).left.ker.support.carrier : Set W.carrier) = range (D.inclusion a).left := by
    let f : (D.component a).carrier ⟶ W.carrier := (D.inclusion a).left
    let : IsClosedImmersion f := D.closedInclusion a
    exact (Scheme.Hom.support_ker f).trans f.isClosedEmbedding.isClosed_range.closure_eq
  rw [Scheme.IdealSheafData.range_subschemeι, divisorIntersectionIdeal,
    Scheme.IdealSheafData.support_iSup, TopologicalSpace.Closeds.coe_iInf]
  exact iInter_congr (fun a => h a.1)

/-- An affine neighborhood misses every boundary component absent at
its center. If the center lies on the boundary, the neighborhood can
be chosen to meet only one component of the deepest intersection. -/
theorem CompactSNCBoundary.exists_affineAt {x : W.carrier} {V : W.carrier.Opens} (hx : x ∈ V) :
    ∃ U : W.carrier.affineOpens,
      x ∈ U.1 ∧ U.1 ≤ V ∧
      (∀ a ∉ D.activeAt x, Disjoint (U.1 : Set W.carrier) (range (D.inclusion a).left)) ∧
      ∀ hs : (D.activeAt x).Nonempty,
        let I := divisorIntersectionIdeal D.component D.inclusion (D.activeAt x)
        let L := D.intersections (D.activeAt x) hs
        ∃ k : Fin L.count, (U.1 : Set W.carrier) ∩ range I.subschemeι ⊆
          range (L.inclusion k ≫ I.subschemeι) := by
  classical
  let s := D.activeAt x
  let bad : Set W.carrier := ⋃ a : {a // a ∉ s}, range (D.inclusion a.1).left
  have hBad : IsClosed bad := isClosed_iUnion_of_finite (fun a => by
    let _ := D.closedInclusion a.1
    exact (D.inclusion a.1).left.isClosedEmbedding.isClosed_range)
  have hxBad : x ∉ bad := by
    rintro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact a.2 ((D.mem_activeAt x a.1).mpr ha)
  let V₀ : W.carrier.Opens := V ⊓ ⟨badᶜ,hBad.isOpen_compl⟩
  have hx₀ : x ∈ V₀ := ⟨hx,hxBad⟩
  have hAvoid {U : W.carrier.Opens} (hU : U ≤ V₀) :
      ∀ a ∉ s, Disjoint (U : Set W.carrier) (range (D.inclusion a).left) := by
    intro a ha
    refine Set.disjoint_left.mpr (fun z hz hzD => ?_)
    exact (hU hz).2 (mem_iUnion.mpr ⟨⟨a,ha⟩,hzD⟩)
  by_cases hs : s.Nonempty
  · let I := divisorIntersectionIdeal D.component D.inclusion s
    let L := D.intersections s hs
    have hxI : x ∈ range I.subschemeι := by
      rw [D.range_intersection]
      exact mem_iInter.mpr (fun a => (D.mem_activeAt x a.1).mp a.2)
    obtain ⟨y,hy⟩ := hxI
    have hyL : y ∈ ⋃ k, range (L.inclusion k) := by rw [L.cover]; trivial
    obtain ⟨k,hk⟩ := mem_iUnion.mp hyL
    let other : Set W.carrier := ⋃ l : {l : Fin L.count // l ≠ k},
      range (L.inclusion l.1 ≫ I.subschemeι)
    have hOther : IsClosed other := isClosed_iUnion_of_finite (fun l => by
      let _ := L.closedInclusion l.1
      exact (L.inclusion l.1 ≫ I.subschemeι).isClosedEmbedding.isClosed_range)
    have hxOther : x ∉ other := by
      intro hh
      obtain ⟨l,z,hz⟩ := mem_iUnion.mp hh
      have hzy : L.inclusion l.1 z = y :=
        I.subschemeι.isClosedEmbedding.injective (hz.trans hy.symm)
      exact Set.disjoint_left.mp (L.disjointInclusions l.2) (mem_range_self z) (hzy.symm ▸ hk)
    let V₁ : W.carrier.Opens := V₀ ⊓ ⟨otherᶜ,hOther.isOpen_compl⟩
    obtain ⟨U,hU,hxU,hU₁⟩ := exists_isAffineOpen_mem_and_subset
      (U := V₁) (show x ∈ V₁ from ⟨hx₀,hxOther⟩)
    have hU₀ : U ≤ V₀ := fun _ h => (hU₁ h).1
    refine ⟨⟨U,hU⟩,hxU,hU₀.trans inf_le_left,hAvoid hU₀,fun hs' => ?_⟩
    change ∃ k : Fin L.count, (U : Set W.carrier) ∩ range I.subschemeι ⊆
      range (L.inclusion k ≫ I.subschemeι)
    refine ⟨k,fun z hz => ?_⟩
    obtain ⟨p,hp⟩ := hz.2
    have hpL : p ∈ ⋃ l, range (L.inclusion l) := by rw [L.cover]; trivial
    obtain ⟨l,q,hq⟩ := mem_iUnion.mp hpL
    have hzL : z ∈ range (L.inclusion l ≫ I.subschemeι) := ⟨q,congrArg I.subschemeι hq |>.trans hp⟩
    by_cases h : l = k
    · subst l
      exact hzL
    · exact ((hU₁ hz.1).2 (mem_iUnion.mpr ⟨⟨l,h⟩,hzL⟩)).elim
  · obtain ⟨U,hU,hxU,hU₀⟩ := exists_isAffineOpen_mem_and_subset hx₀
    exact ⟨⟨U,hU⟩,hxU,(show U ≤ V₀ from hU₀).trans inf_le_left,
      hAvoid hU₀,fun hs' => (hs hs').elim⟩

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
