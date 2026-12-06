import MumfordUpstream.FiniteJetCenterSpecialization
import MumfordUpstream.CubicRelativeCorrectedAmbient

/-! The corrected finite-order center specializes to the actual center in the specialized affine frame. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

private theorem map_comap_equiv_of_commute {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (e : A ≃+* A) (e' : B ≃+* B)
    (h : f.comp e.toRingHom = e'.toRingHom.comp f) (I : Ideal A) :
    (I.comap e.toRingHom).map f = (I.map f).comap e'.toRingHom := by
  have hF (x : A) : f (e x) = e' (f x) := RingHom.congr_fun h x
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change e' (f x) ∈ I.map f
    rw [← hF]
    exact Ideal.mem_map_of_mem f hx
  · intro y hy
    change e' y ∈ I.map f at hy
    obtain ⟨x,hx,hx'⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
    have hMem : f (e.symm x) ∈ (I.comap e.toRingHom).map f := by
      apply Ideal.mem_map_of_mem f
      change e (e.symm x) ∈ I
      rwa [e.apply_symm_apply]
    have he : f (e.symm x) = y := by
      apply e'.injective
      rw [← hF,e.apply_symm_apply,hx']
    exact he ▸ hMem

section

variable {R S : Type} [CommRing R] [CommRing S]

theorem quadraticSubstitution_map (f : R →+* S) (D : Fin 5 → MvPolynomial (Fin 5) R) :
    (MvPolynomial.map f).comp (quadraticSubstitution D).toRingHom =
      (quadraticSubstitution (fun i => (D i).map f)).toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [quadraticSubstitution]
  · intro i
    change (MvPolynomial.map f) (quadraticSubstitution D (X i)) =
      quadraticSubstitution (fun i => (D i).map f) ((MvPolynomial.map f) (X i))
    rw [MvPolynomial.map_X,show quadraticSubstitution D (X i) = X i + D i from aeval_X _ _,
      show quadraticSubstitution (fun i => (D i).map f) (X i) = X i + (D i).map f from aeval_X _ _]
    rw [(MvPolynomial.map (σ := Fin 5) f).map_add,MvPolynomial.map_X]

private theorem relativeNewtonCorrectionVector_map (f : R →+* S) (D : Fin 4 → BranchPolynomial R) :
    (fun i => (relativeNewtonCorrectionVector D i).map f) =
      relativeNewtonCorrectionVector (fun i => (D i).map f) := by
  funext i
  fin_cases i <;> simp [relativeNewtonCorrectionVector,MvPolynomial.map_rename]

/-- The finite-order center used in a relative chart gives the exact
corrected center under specialization, including its schematic thickness. -/
theorem relativeFramedCenter_specializes (f : R →+* S) (hf : Function.Surjective f)
    [Nontrivial R]
    (e : RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R)
    (e' : RelativeNewtonCoordinates S ≃ₐ[S] RelativeNewtonCoordinates S)
    (he : (MvPolynomial.map f).comp e.toRingHom = e'.toRingHom.comp (MvPolynomial.map f))
    (D : Fin 4 → BranchPolynomial R) (hD : ∀ j, (D j).IsHomogeneous 2) :
    (relativeFramedCenter e D).map (MvPolynomial.map f) =
      relativeFramedCenter e' (fun j => (D j).map f) := by
  let g := MvPolynomial.map (σ := Fin 5) f
  let φ := (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom
  let ψ := (quadraticSubstitution (relativeNewtonCorrectionVector (fun j => (D j).map f))).toRingHom
  let I := relativeNewtonOriginIdeal R
  let J := relativeAmpleMonomialIdeal R
  have hg : Function.Surjective g := MvPolynomial.map_surjective _ hf
  have hφ : ∀ x, φ x - x ∈ I^2 := quadraticSubstitution_sub_mem _ (relativeNewtonCorrectionVector_quadratic D hD)
  have hc : g.comp φ = ψ.comp g := by
    change g.comp (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom = _
    rw [quadraticSubstitution_map,relativeNewtonCorrectionVector_map]
  have hK : (J.comap φ).map g = (relativeAmpleMonomialIdeal S).comap ψ := by
    have hIJ : I^90 ≤ J := by
      change relativeNewtonOriginIdeal R ^ 90 ≤ relativeAmpleMonomialIdeal R
      exact relativeOriginIdeal_pow_le_ampleMonomialIdeal R
    have hQ := tangentCenter_map_comap_specialization I φ J hφ 90 hIJ g hg ψ hc
    have hJ : J.map g = relativeAmpleMonomialIdeal S := relativeAmpleMonomialIdeal_map R f
    exact hQ.trans (congrArg (Ideal.comap ψ) hJ)
  change ((J.comap φ).comap e.toRingHom).map g = ((relativeAmpleMonomialIdeal S).comap ψ).comap e'.toRingHom
  rw [map_comap_equiv_of_commute g hg e.toRingEquiv e'.toRingEquiv he,hK]

end

#print axioms relativeFramedCenter_specializes

end
end Mumford.Cubic.Toric
