import Mumford.CubicToricChartPolynomial
import Mathlib.AlgebraicGeometry.Gluing

/-! Character rings are indexed by ray sets. This makes a common face
the same affine scheme in every containing chart. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 6500000

def chartRaySet (a : Fin 29) : Finset (Fin 11) :=
  Finset.univ.image (chart a).point

theorem mem_chartRaySet (a : Fin 29) (p : Fin 11) : p ∈ chartRaySet a ↔ rayInChart p a := by
  simp [chartRaySet,rayInChart,eq_comm]

abbrev NewtonFace := {S : Finset (Fin 11) // ∃ a : Fin 29, S ⊆ chartRaySet a}

def maximalFace (a : Fin 29) : NewtonFace := ⟨chartRaySet a,⟨a,le_rfl⟩⟩

def faceInter (S T : NewtonFace) : NewtonFace :=
  ⟨S.val ∩ T.val, let ⟨a,ha⟩ := S.property; ⟨a, Finset.inter_subset_left.trans ha⟩⟩

theorem faceInter_le_left (S T : NewtonFace) : faceInter S T ≤ S := Finset.inter_subset_left

theorem faceInter_le_right (S T : NewtonFace) : faceInter S T ≤ T := Finset.inter_subset_right

def faceIndices (a : Fin 29) (S : NewtonFace) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => (chart a).point i ∈ S.val)

theorem mem_faceIndices (a : Fin 29) (S : NewtonFace) (i : Fin 5) :
    i ∈ faceIndices a S ↔ (chart a).point i ∈ S.val := by simp [faceIndices]

theorem faceIndices_mono (a : Fin 29) {S T : NewtonFace} (h : S ≤ T) :
    faceIndices a S ⊆ faceIndices a T := fun i hi => (mem_faceIndices a T i).mpr (h ((mem_faceIndices a S i).mp hi))

def rayCharacterMonoid (S : NewtonFace) : AddSubmonoid LatticeCharacter where
  carrier := {u | ∀ p ∈ S.val, 0 ≤ characterPairing u p}
  zero_mem' p _ := by simp [characterPairing]
  add_mem' {u v} hu hv p hp := by
    simpa only [characterPairing,Pi.add_apply,add_mul,Finset.sum_add_distrib] using add_nonneg (hu p hp) (hv p hp)

def rayCharacterRestriction {S T : NewtonFace} (h : S ≤ T) :
    rayCharacterMonoid T →+ rayCharacterMonoid S where
  toFun u := ⟨u.val,fun p hp => u.property p (h hp)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def rayMonoidFaceEquiv (a : Fin 29) (S : NewtonFace) (hS : S ≤ maximalFace a) :
    rayCharacterMonoid S ≃+ faceMonoid a (faceIndices a S) where
  toFun u := ⟨u.val,fun i hi => by
    rw [chartCharacterPowers_eq_pairing]
    exact u.property ((chart a).point i) ((mem_faceIndices a S i).mp hi)⟩
  invFun u := ⟨u.val,fun p hp => by
    obtain ⟨i,hi⟩ := (mem_chartRaySet a p).mp (hS hp)
    rw [hi,← chartCharacterPowers_eq_pairing]
    exact u.property i ((mem_faceIndices a S i).mpr (hi ▸ hp))⟩
  left_inv u := Subtype.ext rfl
  right_inv u := Subtype.ext rfl
  map_add' _ _ := rfl

abbrev NewtonFaceRing (S : NewtonFace) := AddMonoidAlgebra ℂ (rayCharacterMonoid S)

def rayRingRestriction {S T : NewtonFace} (h : S ≤ T) : NewtonFaceRing T →+* NewtonFaceRing S :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (rayCharacterRestriction h)

theorem rayRingRestriction_refl (S : NewtonFace) :
    rayRingRestriction (S := S) le_rfl = RingHom.id _ := by
  unfold rayRingRestriction
  exact AddMonoidAlgebra.mapDomainRingHom_id

theorem rayRingRestriction_comp {S T U : NewtonFace} (hS : S ≤ T) (hT : T ≤ U) :
    (rayRingRestriction hS).comp (rayRingRestriction hT) = rayRingRestriction (hS.trans hT) := by
  rw [rayRingRestriction,rayRingRestriction,← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

def newtonFaceRingFunctor : NewtonFaceᵒᵖ ⥤ CommRingCat := {
  obj S := CommRingCat.of (NewtonFaceRing S.unop)
  map f := CommRingCat.ofHom (rayRingRestriction (leOfHom f.unop))
  map_id S := by
    rw [rayRingRestriction_refl]
    rfl
  map_comp f g := by
    exact congrArg CommRingCat.ofHom (rayRingRestriction_comp (leOfHom g.unop) (leOfHom f.unop)).symm
}

def newtonFaceScheme : NewtonFace ⥤ Scheme :=
  newtonFaceRingFunctor.rightOp ⋙ Scheme.Spec

def rayRingFaceEquiv (a : Fin 29) (S : NewtonFace) (hS : S ≤ maximalFace a) :
    NewtonFaceRing S ≃+* FaceRing a (faceIndices a S) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (rayMonoidFaceEquiv a S hS)

theorem rayRingRestriction_factors (a : Fin 29) (S T : NewtonFace)
    (h : S ≤ T) (hT : T ≤ maximalFace a) :
    (rayRingFaceEquiv a S (h.trans hT)).toRingHom.comp (rayRingRestriction h) =
      (faceToSubface a (faceIndices_mono a h)).comp (rayRingFaceEquiv a T hT).toRingHom := by
  change (AddMonoidAlgebra.mapDomainRingHom ℂ (rayMonoidFaceEquiv a S (h.trans hT)).toAddMonoidHom).comp
    (AddMonoidAlgebra.mapDomainRingHom ℂ (rayCharacterRestriction h)) =
      (AddMonoidAlgebra.mapDomainRingHom ℂ (faceMonoidMap a (faceIndices_mono a h))).comp
        (AddMonoidAlgebra.mapDomainRingHom ℂ (rayMonoidFaceEquiv a T hT).toAddMonoidHom)
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp,← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

#print axioms rayRingRestriction_factors

end
end Mumford.Cubic.Toric
