import Mumford.ComplexOpenAvoidFinite
import MumfordUpstream.CurveFinitePunctures

/-! A coordinate-hyperplane complement satisfies the connected
neighborhood basis condition for the rational constant sheaf. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open CategoryTheory TopologicalSpace Metric Set
open Mumford.CurveConstantExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem pathConnected_preimage_open {X : TopCat.{0}} (U W : Opens X)
    (h : IsPathConnected ((W : Set X) ∩ (U : Set X))) :
    PathConnectedSpace ((Opens.map U.inclusion').obj W) := by
  let K : Set U := Subtype.val ⁻¹' (W : Set X)
  change PathConnectedSpace K
  apply (isPathConnected_iff_pathConnectedSpace (F := K)).mp
  have h' := h.preimage_coe (U := (U : Set X)) inter_subset_right
  have he : (Subtype.val ⁻¹' ((W : Set X) ∩ (U : Set X)) : Set U) = K := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
  exact he ▸ h'

/-- A chart identifying the open with the nonzero-coordinate locus gives
connected arbitrarily small ambient and open neighborhoods. -/
theorem connectedNeighborhoods_of_normalCoordinateChart
    {X : TopCat.{0}} {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : Opens X) (x : X) (hxV : x ∈ V)
    (e : OpenPartialHomeomorph X ((J → ℂ) × E)) (hx : x ∈ e.source)
    (hU : ∀ y ∈ e.source, y ∈ U ↔ ∀ j, (e y).1 j ≠ 0) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧
      PathConnectedSpace W ∧ PathConnectedSpace ((Opens.map U.inclusion').obj W) := by
  let T := e.target ∩ e.symm ⁻¹' (V : Set X)
  have hT : IsOpen T := e.isOpen_inter_preimage_symm V.isOpen
  have hxT : e x ∈ T := ⟨e.map_source hx, by
    change e.symm (e x) ∈ V
    rwa [e.left_inv hx]⟩
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hT (e x) hxT
  let B := ball (e x) r
  let W : Opens X := ⟨e.symm '' B,
    e.symm.isOpen_image_of_subset_source isOpen_ball (fun z hz => (hB hz).1)⟩
  have hxW : x ∈ W := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have hWV : W ≤ V := by
    rintro y ⟨z,hz,rfl⟩
    exact (hB hz).2
  have hWP : IsPathConnected (W : Set X) :=
    (isPathConnected_ball hr).image' (e.symm.continuousOn.mono (fun z hz => (hB hz).1))
  let N : Set ((J → ℂ) × E) := {z ∈ B | ∀ j, z.1 j ≠ 0}
  have hN :
      N = (univ.pi fun j => ball ((e x).1 j) r \ {0}) ×ˢ ball (e x).2 r := by
    ext z
    change (z ∈ B ∧ ∀ j, z.1 j ≠ 0) ↔ _
    rw [show B = ball (e x).1 r ×ˢ ball (e x).2 r from (ball_prod_same _ _ _).symm]
    simp only [Set.mem_prod, ball_pi _ hr, Set.mem_univ_pi,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,h₂⟩
      exact ⟨fun j => ⟨h₀ j,h₂ j⟩,h₁⟩
    · rintro ⟨h₀,h₁⟩
      exact ⟨⟨fun j => (h₀ j).1,h₁⟩,fun j => (h₀ j).2⟩
  have hNP : IsPathConnected N := by
    rw [hN]
    exact (IsPathConnected.pi
      (fun j => Mumford.ComplexOpenAvoidFinite.isPathConnected_ball_remove_finite
        ((e x).1 j) hr (Set.finite_singleton 0))).prod (isPathConnected_ball hr)
  have hImage : e.symm '' N = (W : Set X) ∩ (U : Set X) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hNz⟩,rfl⟩
      have hzT : z ∈ e.target := (hB hz).1
      refine ⟨⟨z,hz,rfl⟩,(hU _ (e.map_target hzT)).mpr ?_⟩
      rw [e.right_inv hzT]
      exact hNz
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      have hzT : z ∈ e.target := (hB hz).1
      have hc := (hU _ (e.map_target hzT)).mp hy
      rw [e.right_inv hzT] at hc
      exact ⟨z,⟨hz,hc⟩,rfl⟩
  have hIntersection : IsPathConnected ((W : Set X) ∩ (U : Set X)) := by
    rw [← hImage]
    exact hNP.image' (e.symm.continuousOn.mono (fun z hz => (hB hz.1).1))
  exact ⟨W,hxW,hWV,isPathConnected_iff_pathConnectedSpace.mp hWP,
    pathConnected_preimage_open U W hIntersection⟩

#print axioms connectedNeighborhoods_of_normalCoordinateChart

end

end MumfordUpstream.RelativeBoundaryCoordinates
