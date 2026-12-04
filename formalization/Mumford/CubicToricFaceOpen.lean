import Mumford.CubicToricFaceDiagram

/-! Each inclusion in the ray-face diagram induces the actual
principal open specified by its discarded coordinate factors. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 5900000

def rayFaceDenominator (a : Fin 29) (S T : NewtonFace) (hT : T ≤ maximalFace a) :
    NewtonFaceRing T :=
  (rayRingFaceEquiv a T hT).symm (faceMonomial a (faceIndices a S) (faceIndices a T))

theorem rayRingRestriction_away (a : Fin 29) {S T : NewtonFace} (h : S ≤ T) (hT : T ≤ maximalFace a) :
    letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := (rayRingRestriction h).toAlgebra
    IsLocalization.Away (rayFaceDenominator a S T hT) (NewtonFaceRing S) := by
  let fs := faceIndices a S
  let ft := faceIndices a T
  let hi : fs ⊆ ft := faceIndices_mono a h
  let es := rayRingFaceEquiv a S (h.trans hT)
  let et := rayRingFaceEquiv a T hT
  let f := rayRingRestriction h
  let g := faceToSubface a hi
  let d := faceMonomial a fs ft
  let p := rayFaceDenominator a S T hT
  letI : Algebra (FaceRing a ft) (FaceRing a fs) := g.toAlgebra
  letI : IsLocalization.Away d (FaceRing a fs) := subfaceRing_isLocalization a hi
  have he (r : NewtonFaceRing T) : es (f r) = g (et r) :=
    congrFun (congrArg DFunLike.coe (rayRingRestriction_factors a S T h hT)) r
  have hp : et p = d := et.apply_symm_apply d
  have hUnit : IsUnit (f p) := by
    let dd : Submonoid.powers d := ⟨d,⟨1,by simp⟩⟩
    have hu : IsUnit (g d) := IsLocalization.map_units (FaceRing a fs) dd
    have huv := hu.map es.symm.toMonoidHom
    change IsUnit (es.symm (g d)) at huv
    rwa [← hp,← he,es.symm_apply_apply] at huv
  letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := f.toAlgebra
  apply IsLocalization.Away.mk _ hUnit
  · intro x
    obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj d (es x)
    refine ⟨n,et.symm c,es.injective ?_⟩
    change es (x * f p ^ n) = es (f (et.symm c))
    rw [map_mul,map_pow,he,he,hp,et.apply_symm_apply]
    exact hc
  · intro r s hrs
    have heq : g (et r) = g (et s) := by
      rw [← he,← he]
      exact congrArg es hrs
    have h' := et.injective (faceToSubface_injective a hi heq)
    exact ⟨0,by rw [h']⟩

theorem rayFaceSpec_openImmersion (a : Fin 29) {S T : NewtonFace}
    (h : S ≤ T) (hT : T ≤ maximalFace a) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (rayRingRestriction h))) := by
  letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := (rayRingRestriction h).toAlgebra
  letI := rayRingRestriction_away a h hT
  exact IsOpenImmersion.of_isLocalization (rayFaceDenominator a S T hT)

theorem rayFaceSpec_range (a : Fin 29) {S T : NewtonFace} (h : S ≤ T) (hT : T ≤ maximalFace a) :
    Set.range (PrimeSpectrum.comap (rayRingRestriction h)) =
      (PrimeSpectrum.basicOpen (rayFaceDenominator a S T hT) : Set (PrimeSpectrum (NewtonFaceRing T))) := by
  letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := (rayRingRestriction h).toAlgebra
  letI := rayRingRestriction_away a h hT
  exact PrimeSpectrum.localization_away_comap_range (NewtonFaceRing S) (rayFaceDenominator a S T hT)

#print axioms rayRingRestriction_away
#print axioms rayFaceSpec_openImmersion

end
end Mumford.Cubic.Toric
