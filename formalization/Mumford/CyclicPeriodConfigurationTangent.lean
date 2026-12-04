import Mumford.CyclicPeriodResidues

/-! The infinitesimal quotient by projective transformations and the
affine coordinates of the fixed-three configuration slice. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def branchIndexSplit : IncidenceIndex ≃ Fin 3 ⊕ Fin 5 :=
  (Equiv.sumCongr (finSumFinEquiv (m := 3) (n := 1)).symm (Equiv.refl (Fin 4))).trans
    ((Equiv.sumAssoc (Fin 3) (Fin 1) (Fin 4)).trans
      (Equiv.sumCongr (Equiv.refl (Fin 3)) (finSumFinEquiv (m := 1) (n := 4))))

def fixedBranchIndex (i : Fin 3) : IncidenceIndex := branchIndexSplit.symm (.inl i)
def movingBranchIndex (i : Fin 5) : IncidenceIndex := branchIndexSplit.symm (.inr i)

theorem fixedBranchIndex_injective : Function.Injective fixedBranchIndex :=
  branchIndexSplit.symm.injective.comp Sum.inl_injective

theorem movingBranchIndex_injective : Function.Injective movingBranchIndex :=
  branchIndexSplit.symm.injective.comp Sum.inr_injective

variable {K : Type*}

def fromSlice (a : Fin 3 → K) (x : Fin 5 → K) : IncidenceIndex → K :=
  Sum.elim a x ∘ branchIndexSplit

@[simp] theorem fromSlice_at_fixed (a : Fin 3 → K) (x : Fin 5 → K) (j : Fin 3) :
    fromSlice a x (fixedBranchIndex j) = a j := by simp [fromSlice,fixedBranchIndex]

@[simp] theorem fromSlice_at_moving (a : Fin 3 → K) (x : Fin 5 → K) (j : Fin 5) :
    fromSlice a x (movingBranchIndex j) = x j := by simp [fromSlice,movingBranchIndex]

theorem fromSlice_extract (p : IncidenceIndex → K) :
    fromSlice (p ∘ fixedBranchIndex) (p ∘ movingBranchIndex) = p := by
  funext j
  obtain ⟨i,rfl⟩ := branchIndexSplit.symm.surjective j
  cases i <;> simp [fromSlice,fixedBranchIndex,movingBranchIndex]

variable [Field K]

def coordinateRestriction {n : ℕ} (i : Fin n → IncidenceIndex) :
    (IncidenceIndex → K) →ₗ[K] (Fin n → K) where
  toFun v j := v (i j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The infinitesimal projective action evaluates vector fields of
degree at most two at each of the eight branch points. -/
def projectiveTangent (p : IncidenceIndex → K) : degreeLT K 3 →ₗ[K] (IncidenceIndex → K) where
  toFun f i := f.val.eval (p i)
  map_add' f g := by ext i; simp
  map_smul' a f := by ext i; simp [eval_smul]

private def fixedInterpolation (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (Fin 3 → K) ≃ₗ[K] degreeLT K 3 :=
  (evaluationCoordinates (p ∘ fixedBranchIndex) (hp.comp fixedBranchIndex_injective)).symm

private def normalizedTangent (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (IncidenceIndex → K) →ₗ[K] (IncidenceIndex → K) :=
  LinearMap.id - ((projectiveTangent p).comp
    ((fixedInterpolation p hp).toLinearMap.comp (coordinateRestriction fixedBranchIndex)))

private theorem normalizedTangent_fixed (p : IncidenceIndex → K) (hp : Function.Injective p)
    (v : IncidenceIndex → K) (j : Fin 3) : normalizedTangent p hp v (fixedBranchIndex j) = 0 := by
  let e := evaluationCoordinates (p ∘ fixedBranchIndex) (hp.comp fixedBranchIndex_injective)
  let w := coordinateRestriction fixedBranchIndex v
  have h := congrFun (e.apply_symm_apply w) j
  change v (fixedBranchIndex j) - e (e.symm w) j = 0
  rw [h]
  exact sub_self _

def restrictNormalizedTangent (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (IncidenceIndex → K) →ₗ[K] (Fin 5 → K) :=
  (coordinateRestriction movingBranchIndex).comp (normalizedTangent p hp)

theorem restrictNormalizedTangent_ker (p : IncidenceIndex → K) (hp : Function.Injective p) :
    LinearMap.ker (restrictNormalizedTangent p hp) = LinearMap.range (projectiveTangent p) := by
  ext v
  constructor
  · intro h
    have hm : restrictNormalizedTangent p hp v = 0 := LinearMap.mem_ker.mp h
    have hv : normalizedTangent p hp v = 0 := by
      funext j
      obtain ⟨i,rfl⟩ := branchIndexSplit.symm.surjective j
      cases i with
      | inl i => exact normalizedTangent_fixed p hp v i
      | inr i => exact congrFun hm i
    refine ⟨fixedInterpolation p hp (coordinateRestriction fixedBranchIndex v),?_⟩
    exact (sub_eq_zero.mp hv).symm
  · rintro ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    let e := evaluationCoordinates (p ∘ fixedBranchIndex) (hp.comp fixedBranchIndex_injective)
    have h : normalizedTangent p hp (projectiveTangent p q) = 0 := by
      change projectiveTangent p q - projectiveTangent p (e.symm (e q)) = 0
      rw [e.symm_apply_apply,sub_self]
    rw [restrictNormalizedTangent,LinearMap.comp_apply,h,map_zero]

theorem restrictNormalizedTangent_surjective (p : IncidenceIndex → K) (hp : Function.Injective p) :
    Function.Surjective (restrictNormalizedTangent p hp) := by
  intro w
  let v := fromSlice (0 : Fin 3 → K) w
  have hF : coordinateRestriction fixedBranchIndex v = 0 := by
    funext j
    exact fromSlice_at_fixed _ _ _
  have hV : normalizedTangent p hp v = v := by
    change v - projectiveTangent p (fixedInterpolation p hp (coordinateRestriction fixedBranchIndex v)) = v
    rw [hF,map_zero,map_zero,sub_zero]
  refine ⟨v,?_⟩
  rw [restrictNormalizedTangent,LinearMap.comp_apply,hV]
  funext j
  exact fromSlice_at_moving _ _ _

/-- Quotienting by the exact infinitesimal projective action leaves the
five tangent coordinates of the fixed-three slice. -/
def projectiveTangentQuotient (p : IncidenceIndex → K) (hp : Function.Injective p) :
    ((IncidenceIndex → K) ⧸ LinearMap.range (projectiveTangent p)) ≃ₗ[K] (Fin 5 → K) :=
  (Submodule.quotEquivOfEq _ _ (restrictNormalizedTangent_ker p hp).symm).trans
    ((restrictNormalizedTangent p hp).quotKerEquivOfSurjective (restrictNormalizedTangent_surjective p hp))

/-- The matrix path inducing the degree-two infinitesimal vector field is
invertible near the identity. -/
theorem mobius_path_det_ne_zero (a b c : ℂ) :
    ∀ᶠ s in 𝓝 (0 : ℂ), (1 + s * b) + s^2 * a * c ≠ 0 := by
  have h : Continuous (fun s : ℂ => (1 + s * b) + s^2 * a * c) := by fun_prop
  exact h.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simp))

/-- The actual Möbius transformation path has the indicated derivative. -/
theorem mobius_path_hasDeriv (a b c t : ℂ) :
    HasDerivAt (fun s : ℂ => ((1 + s*b)*t+s*a)/(1-s*c*t)) (a+b*t+c*t^2) 0 := by
  have hn : HasDerivAt (fun s : ℂ => (1+s*b)*t+s*a) (b*t+a) 0 := by
    simpa only [one_mul,Pi.add_def,id_eq] using
      ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add 1).mul_const t).add
        ((hasDerivAt_id (0 : ℂ)).mul_const a)
  have hd : HasDerivAt (fun s : ℂ => 1-s*c*t) (-(c*t)) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const c).mul_const t).const_sub 1
    simpa only [one_mul,id_eq] using h
  convert hn.div hd (by norm_num) using 1
  simp
  ring

#print axioms projectiveTangentQuotient
#print axioms mobius_path_hasDeriv

end

end Mumford.CyclicPeriodField
