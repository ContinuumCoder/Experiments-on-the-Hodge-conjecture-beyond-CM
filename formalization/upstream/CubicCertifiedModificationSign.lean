import MumfordUpstream.CubicRelativeAmbientSign
import MumfordUpstream.CubicCertifiedCorrectedModification
import MumfordUpstream.OpenModificationInvolution
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.Functor

/-! The covering involution lifts to the proper relative modification of both marked sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Resolution.Blowups Blowup.Functor.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

private theorem relativeFramedCenter_comap_deck {R : Type} [CommRing R]
    (e : RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R) (D : Fin 4 → BranchPolynomial R)
    (he : (relativeDeckRingHom 0).comp e.toRingHom = e.toRingHom.comp (relativeDeckRingHom 4)) :
    (relativeFramedCenter e D).comap (relativeDeckRingHom 4) = relativeFramedCenter e D := by
  let C := (relativeAmpleMonomialIdeal R).comap (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom
  have h (x : RelativeNewtonCoordinates R) : relativeDeckPolynomial 0 (e x) = e (relativeDeckPolynomial 4 x) :=
    RingHom.congr_fun he x
  ext x
  change e (relativeDeckPolynomial 4 x) ∈ C ↔ e x ∈ C
  rw [← h]
  change e x ∈ C.comap (relativeDeckPolynomial 0).toRingHom ↔ _
  rw [relativeCorrectedCenter_comap_deck]

private theorem relativeTwoFramedCenters_map_deck {R : Type} [CommRing R]
    (e : Fin 2 → RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R)
    (D : Fin 2 → Fin 4 → BranchPolynomial R)
    (he : ∀ j, (relativeDeckRingHom 0).comp (e j).toRingHom = (e j).toRingHom.comp (relativeDeckRingHom 4)) :
    (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map (relativeDeckRingHom 4) =
      relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1) := by
  let δ := relativeDeckRingHom (R := R) 4
  let J := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
  have h : J.comap δ = J := by
    dsimp only [J,δ]
    rw [Ideal.comap_inf,relativeFramedCenter_comap_deck _ _ (he 0),relativeFramedCenter_comap_deck _ _ (he 1)]
  have hs : Function.Surjective δ := (relativeDeckPolynomial_involutive (R := R) 4).surjective
  change J.map δ = J
  exact (congrArg (Ideal.map δ) h.symm).trans (Ideal.map_comap_of_surjective δ hs J)

local notation "R" => CertifiedFrameRing

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev J := relativeFramedCenter (certifiedRelativeFrameEquiv 0) (D 0) ⊓
  relativeFramedCenter (certifiedRelativeFrameEquiv 1) (D 1)
private abbrev δ := @relativeDeckRingHom R _ 4
private abbrev M := certifiedRelativeCorrectedModification D hD

private theorem certifiedCenter_map : (J D).map δ = J D :=
  relativeTwoFramedCenters_map_deck certifiedRelativeFrameEquiv D certifiedRelativeFrameEquiv_commutes_deck

private def localModificationSign : (M D hD).localModel ⟶ (M D hD).localModel :=
  affineBlowupMapTo (J D) (J D) δ (certifiedCenter_map D)

private theorem localModificationSign_sq : localModificationSign D hD ≫ localModificationSign D hD = 𝟙 _ := by
  have hδ : δ.comp δ = RingHom.id _ := RingHom.ext (relativeDeckPolynomial_involutive 4)
  have hJ : (J D).map (δ.comp δ) = J D := hδ.symm ▸ Ideal.map_id (J D)
  have h := affineBlowupMapTo_comp (J D) (J D) (J D) δ δ (certifiedCenter_map D) (certifiedCenter_map D) hJ
  have hId : affineBlowupMapTo (J D) (J D) (δ.comp δ) hJ = 𝟙 _ := by
    simp only [hδ,affineBlowupMapTo_id]
  exact h.symm.trans hId

private theorem ambientSign_preserves_outside {x : cubicRelativeAmbient R} (hx : x ∈ (M D hD).outside) :
    cubicRelativeAmbientSign R x ∈ (M D hD).outside := by
  have hO : ((M D hD).outside : Set (cubicRelativeAmbient R)) =
      (Set.range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
        Set.range (cubicRelativeSection (certifiedRelativeCenter 1)))ᶜ :=
    cubicRelativeCorrectedModification_outside_carrier certifiedRelativeFrameEquiv certifiedRelativeCenter
      certifiedRelativeFrameEquiv_origin D hD
  have hZ (j : Fin 2) : certifiedRelativeCenter j 4 = 0 := by
    fin_cases j <;> simp [certifiedRelativeCenter,framedCentre]
  have hS (j : Fin 2) (z : Spec (.of R)) :
      cubicRelativeAmbientSign R (cubicRelativeSection (certifiedRelativeCenter j) z) = cubicRelativeSection (certifiedRelativeCenter j) z :=
    congrArg (fun f => f z) (cubicRelativeAmbientSign_section R (certifiedRelativeCenter j) (hZ j))
  have hI : cubicRelativeAmbientSign R (cubicRelativeAmbientSign R x) = x :=
    congrArg (fun f => f x) (cubicRelativeAmbientSign_sq R)
  change x ∈ ((M D hD).outside : Set (cubicRelativeAmbient R)) at hx
  change cubicRelativeAmbientSign R x ∈ ((M D hD).outside : Set (cubicRelativeAmbient R))
  rw [hO] at hx ⊢
  rintro (⟨z,hz⟩ | ⟨z,hz⟩)
  · exact hx (Or.inl ⟨z,(hS 0 z).symm.trans ((congrArg (cubicRelativeAmbientSign R) hz).trans hI)⟩)
  · exact hx (Or.inr ⟨z,(hS 1 z).symm.trans ((congrArg (cubicRelativeAmbientSign R) hz).trans hI)⟩)

def certifiedModificationInvolution : (M D hD).Involution where
  base := cubicRelativeAmbientSign R
  chart := cubicRelativeAffineSign R
  localModel := localModificationSign D hD
  base_sq := cubicRelativeAmbientSign_sq R
  chart_sq := cubicRelativeAffineSign_sq R
  localModel_sq := localModificationSign_sq D hD
  chart_over := cubicRelativeAffineSign_embedding R
  localModel_over := affineBlowupMapTo_over _ _ _ _
  outside := fun _ hx => ambientSign_preserves_outside D hD hx

#print axioms certifiedModificationInvolution

end
end MumfordUpstream.CubicAmbientTopology
