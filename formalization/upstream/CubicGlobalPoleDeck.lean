import MumfordUpstream.CubicAmbientPoleSign

/-! # The sign action on global pole forms -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Manifold ContDiff

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem globalComplementSign_involutive (p : ℕ) : Function.Involutive (globalComplementSign p) := by
  intro a
  let W := ↥((⊤ : Opens CompactAmbient) ⊓ ambientComplement)
  have congr_pullback (f g : W → W) (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : f = g) :
      Holomorphic.HolomorphicPullback.pullback f hf p = Holomorphic.HolomorphicPullback.pullback g hg p := by
    subst g
    rfl
  unfold globalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  convert Holomorphic.HolomorphicPullback.pullback_id p a using 2
  apply congr_pullback
  funext x
  apply Subtype.ext
  exact ambientSignHomeomorphism.left_inv x.val

theorem globalPoleSign_involutive (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) : Function.Involutive (globalPoleSign p k S hS) := by
  intro a
  apply Subtype.ext
  exact globalComplementSign_involutive p a.val

/-- Projection to the negative eigenspace of the actual global pole action. -/
def oddGlobalPoleProjection (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (a : GloballyRepresentedPoleForms p k S) :
    GloballyRepresentedPoleForms p k S :=
  (1 / 2 : ℂ) • (a - globalPoleSign p k S hS a)

theorem oddGlobalPoleProjection_odd (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (a : GloballyRepresentedPoleForms p k S) :
    globalPoleSign p k S hS (oddGlobalPoleProjection p k S hS a) = -oddGlobalPoleProjection p k S hS a := by
  apply Subtype.ext
  let σ := globalComplementSign p
  change σ ((1 / 2 : ℂ) • (a.val - σ a.val)) = -((1 / 2 : ℂ) • (a.val - σ a.val))
  let b := (1 / 2 : ℂ)
  have hn : σ (σ a.val) = a.val := globalComplementSign_involutive p a.val
  calc
    _ = b • σ (a.val - σ a.val) := σ.map_smul b _
    _ = b • (σ a.val - σ (σ a.val)) := congrArg (b • ·) (σ.map_sub a.val (σ a.val))
    _ = b • (σ a.val - a.val) := congrArg (fun w => b • (σ a.val - w)) hn
    _ = _ := by rw [← neg_sub, smul_neg]

theorem oddGlobalPoleProjection_fixed (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (a : GloballyRepresentedPoleForms p k S)
    (ha : globalPoleSign p k S hS a = -a) : oddGlobalPoleProjection p k S hS a = a := by
  apply Subtype.ext
  have h : globalComplementSign p a.val = -a.val := congrArg Subtype.val ha
  change (1 / 2 : ℂ) • (a.val - globalComplementSign p a.val) = a.val
  rw [h, sub_neg_eq_add, ← two_smul ℂ a.val, smul_smul]
  norm_num

#print axioms globalPoleSign_involutive
#print axioms oddGlobalPoleProjection_odd

end

end MumfordUpstream.CubicAmbientTopology
