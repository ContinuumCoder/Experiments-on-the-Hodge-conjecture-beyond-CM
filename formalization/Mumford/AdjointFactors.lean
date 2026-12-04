import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.Tactic

/-! # Independent adjoint factors at a non-CM period

The group argument after the projection onto each simple factor is known
to be surjective. The active factor contains a nontrivial element whose
other coordinates are trivial. Its supported subgroup is normal, hence
it contains the full active factor. Transitive relabelling then gives the
remaining factors. Relabelling may also change the basis in each factor.
-/

namespace Mumford.AdjointFactors

open scoped MatrixGroups commutatorElement

variable {ι G : Type*} [Group G] [DecidableEq ι]

def supportedGroup (H : Subgroup (ι → G)) (i : ι) : Subgroup G :=
  H.comap (MonoidHom.mulSingle (fun _ : ι => G) i)

theorem supportedGroup_normal (H : Subgroup (ι → G)) (i : ι)
    (hproj : Function.Surjective (fun h : H => h.val i)) : (supportedGroup H i).Normal := by
  constructor
  intro a ha b
  obtain ⟨v, hv⟩ := hproj b
  change Pi.mulSingle i a ∈ H at ha
  change Pi.mulSingle i (b * a * b⁻¹) ∈ H
  have he : Pi.mulSingle i (b * a * b⁻¹) = v.val * Pi.mulSingle i a * v.val⁻¹ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hv]
    · simp [Pi.mulSingle_eq_of_ne hj]
  rw [he]
  exact H.mul_mem (H.mul_mem v.property ha) (H.inv_mem v.property)

/-- After one factor has been isolated, independent automorphisms of the
factors can accompany the transitive relabelling. -/
theorem eq_top_of_active_factor [Finite ι] [IsSimpleGroup G]
    (H : Subgroup (ι → G)) (active : ι)
    (hproj : Function.Surjective (fun h : H => h.val active))
    (ha : ∃ a : G, a ≠ 1 ∧ Pi.mulSingle active a ∈ H)
    (hrelabel : ∀ i, ∃ (σ : Equiv.Perm ι) (e : ι → G ≃* G), σ active = i ∧
      ∀ v ∈ H, (fun j => e j (v (σ.symm j))) ∈ H) : H = ⊤ := by
  have hactive := (supportedGroup_normal H active hproj).eq_bot_or_eq_top
  have hfull : supportedGroup H active = ⊤ := hactive.resolve_left fun hbot => by
    obtain ⟨a, han, ha⟩ := ha
    have hm : a ∈ supportedGroup H active := ha
    rw [hbot, Subgroup.mem_bot] at hm
    exact han hm
  apply top_unique
  intro w _
  apply Subgroup.pi_mem_of_mulSingle_mem w
  intro i
  obtain ⟨σ, e, hσ, hmove⟩ := hrelabel i
  let a := (e i).symm (w i)
  have ha : Pi.mulSingle active a ∈ H := by
    change a ∈ supportedGroup H active
    rw [hfull]
    exact Subgroup.mem_top a
  have he : (fun j => e j ((Pi.mulSingle active a : ι → G) (σ.symm j))) = Pi.mulSingle i (w i) := by
    funext j
    by_cases hij : j = i
    · subst j
      rw [← hσ, Equiv.symm_apply_apply]
      simp [a, hσ]
    · have hσj : σ.symm j ≠ active := by
        intro hj
        apply hij
        rw [← hσ, ← hj, Equiv.apply_symm_apply]
      simp [Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hσj]
  rw [← he]
  exact hmove _ ha

/-- On the three split projective linear factors, the active-factor
argument uses the actual rank-two projective group. -/
theorem three_adjoint_factors {K : Type*} [Field K] [CharZero K]
    (H : Subgroup (Fin 3 → PSL(2, K))) (active : Fin 3)
    (hproj : Function.Surjective (fun h : H => h.val active))
    (ha : ∃ a : PSL(2, K), a ≠ 1 ∧ Pi.mulSingle active a ∈ H)
    (hrelabel : ∀ i, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → PSL(2, K) ≃* PSL(2, K)), σ active = i ∧
      ∀ v ∈ H, (fun j => e j (v (σ.symm j))) ∈ H) : H = ⊤ := by
  let : IsSimpleGroup PSL(2, K) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple'
    ⟨(2 : K), by norm_num, by norm_num⟩
  exact eq_top_of_active_factor H active hproj ha hrelabel

/-- A subgroup of a perfect group with surjective image modulo a central
subgroup is the whole group. -/
theorem eq_top_of_central_lifts {S : Type*} [Group S] (H : Subgroup S)
    (hperfect : commutator S = ⊤)
    (hlift : ∀ x : S, ∃ y ∈ H, ∃ z ∈ Subgroup.center S, x = y * z) : H = ⊤ := by
  apply top_unique
  rw [← hperfect, commutator_eq_closure]
  rw [Subgroup.closure_le]
  intro g hg
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hg
  obtain ⟨a', ha', z, hz, ha⟩ := hlift a
  obtain ⟨b', hb', w, hw, hb⟩ := hlift b
  have hz' : ⁅z, b' * w⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _).symm
  have hw' : ⁅a', w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hw _)
  have he : ⁅a, b⁆ = ⁅a', b'⁆ := by
    rw [ha, hb, commutatorElement_mul_left_eq_conj_mul, hz', mul_one, mul_inv_cancel, one_mul,
      commutatorElement_mul_right_eq_mul_conj, hw', mul_one, mul_assoc, mul_inv_cancel, mul_one]
  rw [he, commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha' hb') (H.inv_mem ha')) (H.inv_mem hb')

def projectiveProduct (K : Type*) [Field K] : (Fin 3 → SL(2, K)) →* (Fin 3 → PSL(2, K)) where
  toFun x i := QuotientGroup.mk (x i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Surjectivity onto the three adjoint factors already gives the full
action of the three split standard groups. -/
theorem three_standard_factors_of_projective_surjectivity (K : Type*) [Field K] [CharZero K]
    (H : Subgroup (Fin 3 → SL(2, K))) (hH : H.map (projectiveProduct K) = ⊤) : H = ⊤ := by
  have hperfect : commutator SL(2, K) = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : K)) (by norm_num) (by norm_num)
  apply eq_top_of_central_lifts H
  · rw [commutator_def, ← Subgroup.pi_top, Subgroup.commutator_pi_pi_of_finite]
    simp only [← commutator_def, hperfect, Subgroup.pi_top]
  · intro x
    have hx : projectiveProduct K x ∈ H.map (projectiveProduct K) := hH ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨y, hy, y⁻¹ * x, ?_, ?_⟩
    · apply Subgroup.mem_center_iff.mpr
      intro w
      funext i
      have hi : (QuotientGroup.mk (y i) : PSL(2, K)) = QuotientGroup.mk (x i) := congrFun hyx i
      have hzero : (QuotientGroup.mk ((y i)⁻¹ * x i) : PSL(2, K)) = 1 := by
        change QuotientGroup.mk' _ ((y i)⁻¹ * x i) = _
        rw [map_mul, map_inv, show QuotientGroup.mk' _ (y i) = QuotientGroup.mk' _ (x i) from hi,
          inv_mul_cancel]
      exact Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp hzero) (w i)
    · rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The active adjoint factor and its transported copies recover the full
split standard action, including the lift across the central quotient. -/
theorem three_standard_factors_of_active {K : Type*} [Field K] [CharZero K]
    (H : Subgroup (Fin 3 → SL(2, K))) (active : Fin 3)
    (hproj : Function.Surjective (fun h : H.map (projectiveProduct K) => h.val active))
    (ha : ∃ a : PSL(2, K), a ≠ 1 ∧ Pi.mulSingle active a ∈ H.map (projectiveProduct K))
    (hrelabel : ∀ i, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → PSL(2, K) ≃* PSL(2, K)), σ active = i ∧
      ∀ v ∈ H.map (projectiveProduct K), (fun j => e j (v (σ.symm j))) ∈ H.map (projectiveProduct K)) :
    H = ⊤ :=
  three_standard_factors_of_projective_surjectivity K H
    (three_adjoint_factors (H.map (projectiveProduct K)) active hproj ha hrelabel)

#print axioms three_standard_factors_of_active

end Mumford.AdjointFactors
