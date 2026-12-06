import Mumford.CubicNewtonStrictLogCech
import Mumford.CubicNewtonStrictEquationOverlap

/-! The original corrected equation satisfies the bounds needed
for the Čech map into the double-pole coefficient complex. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial Pointwise

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem ray_in_some_maximalFace (p : Fin 11) : ∃ a : Fin 29, p ∈ (maximalFace a).val := by
  revert p
  decide

private theorem Laurent_face_pairing_nonnegative (S : NewtonFace) (G : NewtonFaceRing S)
    {u : LatticeCharacter} (hu : u ∈ (rayRingToLaurent S G).coeff.support) (p : Fin 11) (hp : p ∈ S.val) :
    0 ≤ characterPairing u p := by
  classical
  change u ∈ (Finsupp.mapDomain Subtype.val G.coeff).support at hu
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  exact v.property p hp

theorem correctedStrictLogCech_equationSupport (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0)
    (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let F := normalizedLocalPolynomial κ δ f + G
    ∀ u ∈ (ambientToLaurent (rename variableIndex F)).coeff.support, ∀ p : Fin 11,
      (rayMinimum p : ℤ) ≤ characterPairing u p := by
  classical
  intro F u hu p
  obtain ⟨a,ha⟩ := ray_in_some_maximalFace p
  let S := maximalFace a
  let χ := chartHeightCharacter a rayMinimum
  let V := faceStrictEquation a F S le_rfl
  have hFac : ambientToLaurent (rename variableIndex F) =
      AddMonoidAlgebra.single χ 1 * rayRingToLaurent S V := by
    have h1 := DFunLike.congr_fun (ambientToLaurent_factor S) (rename variableIndex F)
    change rayRingToLaurent S (ambientRingToFace S (rename variableIndex F)) =
      ambientToLaurent (rename variableIndex F) at h1
    rw [← h1,faceStrictEquation_factor κ δ f hκ ht G hG a S le_rfl,map_mul]
    rw [faceHeightMonomial,rayRingToLaurent,AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  rw [hFac] at hu
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset (rayRingToLaurent S V) 1 χ hu)
  rw [← he,characterPairing_add]
  change (rayMinimum p : ℤ) ≤ characterPairing (chartHeightCharacter a rayMinimum) p + characterPairing v p
  rw [chartHeightCharacter_pairing a rayMinimum p ((mem_chartRaySet a p).mp ha)]
  exact le_add_of_nonneg_right (Laurent_face_pairing_nonnegative S V hv p ha)

#print axioms correctedStrictLogCech_equationSupport

end
end Mumford.Cubic.Toric
