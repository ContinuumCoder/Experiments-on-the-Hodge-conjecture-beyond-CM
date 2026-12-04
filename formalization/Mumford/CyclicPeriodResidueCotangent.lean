import Mumford.CyclicPeriodConfigurationTangent

/-! The residue pairing descends to the actual quotient of branch
velocities by infinitesimal projective transformations. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {K : Type*} [Field K]

private theorem markedDivisorComplement_monic (p : IncidenceIndex → K) (j : IncidenceIndex) :
    (markedDivisorComplement p j).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem markedDivisorComplement_natDegree (p : IncidenceIndex → K) (j : IncidenceIndex) :
    (markedDivisorComplement p j).natDegree = 7 := by
  rw [markedDivisorComplement,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

private theorem markedDivisorComplement_coeff_seven (p : IncidenceIndex → K) (j : IncidenceIndex) :
    (markedDivisorComplement p j).coeff 7 = 1 := by
  have h := (markedDivisorComplement_monic p j).leadingCoeff
  rw [leadingCoeff,markedDivisorComplement_natDegree] at h
  exact h

private theorem nodal_eq_markedDivisorPolynomial (p : IncidenceIndex → K) :
    Lagrange.nodal Finset.univ p = markedDivisorPolynomial p := by
  rw [markedDivisorPolynomial_eq_prod]
  rfl

private theorem nodalWeight_eq_inverse_derivative (p : IncidenceIndex → K) (j : IncidenceIndex) :
    Lagrange.nodalWeight Finset.univ p j = ((markedDivisorPolynomial p).derivative.eval (p j))⁻¹ := by
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),nodal_eq_markedDivisorPolynomial]

private theorem nodalQuotient_eq_markedDivisorComplement (p : IncidenceIndex → K) (j : IncidenceIndex) :
    Lagrange.nodal Finset.univ p / (X - C (p j)) = markedDivisorComplement p j :=
  (Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ j)).symm

/-- The sum of the weighted residues vanishes for a numerator with
degree at most six. -/
theorem weightedResidue_sum_zero_of_degree_lt_seven (p : IncidenceIndex → K)
    (hp : Function.Injective p) (F : K[X]) (hF : F.degree < 7) :
    ∑ j, F.eval (p j) / (markedDivisorPolynomial p).derivative.eval (p j) = 0 := by
  have hD : F.degree < ((Finset.univ : Finset IncidenceIndex).card : WithBot ℕ) := by
    calc
      _ < (7 : WithBot ℕ) := hF
      _ ≤ _ := by norm_num [Fintype.card_sum,Fintype.card_fin]
  have hI := Lagrange.eq_interpolate (s := Finset.univ) (v := p) hp.injOn hD
  have h := congrArg (Polynomial.lcoeff K 7) hI
  rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C] at h
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_eq_zero_of_degree_lt hF,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, nodalWeight_eq_inverse_derivative,
    nodalQuotient_eq_markedDivisorComplement, markedDivisorComplement_coeff_seven, mul_one] at h
  simpa only [div_eq_mul_inv, mul_comm] using h.symm

def branchResidueFunctional (p : IncidenceIndex → K) (F : degreeLT K 5) :
    (IncidenceIndex → K) →ₗ[K] K where
  toFun v := ∑ j, (F.val.eval (p j) / (markedDivisorPolynomial p).derivative.eval (p j)) * v j
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem branchResidueFunctional_kills_projectiveTangent (p : IncidenceIndex → K)
    (hp : Function.Injective p) (F : degreeLT K 5) (q : degreeLT K 3) :
    branchResidueFunctional p F (projectiveTangent p q) = 0 := by
  have hDeg : (F.val * q.val).degree < 7 := by
    by_cases hf : F.val = 0
    · rw [hf,zero_mul,degree_zero]
      exact WithBot.bot_lt_coe (7 : ℕ)
    by_cases hq : q.val = 0
    · rw [hq,mul_zero,degree_zero]
      exact WithBot.bot_lt_coe (7 : ℕ)
    have hnF : F.val.natDegree < 5 := by
      have he := mem_degreeLT.mp F.property
      rw [degree_eq_natDegree hf] at he
      exact WithBot.coe_lt_coe.mp he
    have hnq : q.val.natDegree < 3 := by
      have he := mem_degreeLT.mp q.property
      rw [degree_eq_natDegree hq] at he
      exact WithBot.coe_lt_coe.mp he
    rw [degree_eq_natDegree (mul_ne_zero hf hq),natDegree_mul hf hq]
    have h : F.val.natDegree + q.val.natDegree < (7 : ℕ) := by omega
    exact WithBot.coe_lt_coe.mpr h
  have h := weightedResidue_sum_zero_of_degree_lt_seven p hp (F.val * q.val) hDeg
  simpa only [branchResidueFunctional,projectiveTangent,LinearMap.coe_mk,AddHom.coe_mk,eval_mul,
    div_mul_eq_mul_div] using h

/-- The exact functional on the quotient by infinitesimal projective
transformations, given by the simple-pole differential. -/
def branchResidueOnQuotient (p : IncidenceIndex → K)
    (hp : Function.Injective p) (F : degreeLT K 5) :
    Module.Dual K ((IncidenceIndex → K) ⧸ LinearMap.range (projectiveTangent p)) :=
  (LinearMap.range (projectiveTangent p)).liftQ (branchResidueFunctional p F) (by
    rintro _ ⟨q,rfl⟩
    exact LinearMap.mem_ker.mpr (branchResidueFunctional_kills_projectiveTangent p hp F q))

@[simp] theorem branchResidueOnQuotient_mkQ (p : IncidenceIndex → K) (hp : Function.Injective p)
    (F : degreeLT K 5) (v : IncidenceIndex → K) :
    branchResidueOnQuotient p hp F ((LinearMap.range (projectiveTangent p)).mkQ v) =
      branchResidueFunctional p F v := rfl

private def residueCotangentLinear (p : IncidenceIndex → K) (hp : Function.Injective p) :
    degreeLT K 5 →ₗ[K] Module.Dual K ((IncidenceIndex → K) ⧸ LinearMap.range (projectiveTangent p)) where
  toFun := branchResidueOnQuotient p hp
  map_add' F G := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (LinearMap.range (projectiveTangent p)).mkQ_surjective z
    simp only [LinearMap.add_apply,branchResidueOnQuotient_mkQ,branchResidueFunctional,
      LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,eval_add,add_div,add_mul,Finset.sum_add_distrib]
  map_smul' a F := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (LinearMap.range (projectiveTangent p)).mkQ_surjective z
    simp only [branchResidueOnQuotient_mkQ,LinearMap.smul_apply,branchResidueFunctional,
      LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul_of_tower,eval_smul,smul_eq_mul,Finset.mul_sum,
      RingHom.id_apply,mul_div_assoc]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem branchResidueFunctional_single (p : IncidenceIndex → K) (F : degreeLT K 5)
    (i : IncidenceIndex) :
    branchResidueFunctional p F (Pi.single i 1) =
      F.val.eval (p i) / (markedDivisorPolynomial p).derivative.eval (p i) := by
  classical
  change (∑ j, (F.val.eval (p j) / (markedDivisorPolynomial p).derivative.eval (p j)) *
    (Pi.single i 1 : IncidenceIndex → K) j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

private theorem residueCotangentLinear_injective (p : IncidenceIndex → K) (hp : Function.Injective p) :
    Function.Injective (residueCotangentLinear p hp) := by
  intro F G h
  apply (movingResidueCoordinates p hp movingBranchIndex movingBranchIndex_injective).injective
  funext i
  have hV := LinearMap.congr_fun h
    ((LinearMap.range (projectiveTangent p)).mkQ (Pi.single (movingBranchIndex i) 1))
  simpa only [residueCotangentLinear,LinearMap.coe_mk,AddHom.coe_mk,branchResidueOnQuotient_mkQ,
    branchResidueFunctional_single,movingResidueCoordinates_apply] using hV

/-- The actual residue pairing identifies the degree-four numerators
with the dual of the infinitesimal configuration quotient. -/
def residueCotangentEquiv (p : IncidenceIndex → K) (hp : Function.Injective p) :
    degreeLT K 5 ≃ₗ[K] Module.Dual K ((IncidenceIndex → K) ⧸ LinearMap.range (projectiveTangent p)) := by
  apply LinearEquiv.ofBijective (residueCotangentLinear p hp)
  have hEq : Module.finrank K (degreeLT K 5) =
      Module.finrank K (Module.Dual K ((IncidenceIndex → K) ⧸ LinearMap.range (projectiveTangent p))) := by
    rw [Module.finrank_eq_card_basis (degreeLT.basis K 5),Subspace.dual_finrank_eq,
      (projectiveTangentQuotient p hp).finrank_eq,Module.finrank_fintype_fun_eq_card]
  have h := residueCotangentLinear_injective p hp
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp h⟩

@[simp] theorem residueCotangentEquiv_apply (p : IncidenceIndex → K) (hp : Function.Injective p)
    (F : degreeLT K 5) :
    residueCotangentEquiv p hp F = branchResidueOnQuotient p hp F := rfl

#print axioms weightedResidue_sum_zero_of_degree_lt_seven
#print axioms branchResidueOnQuotient
#print axioms residueCotangentEquiv

end

end Mumford.CyclicPeriodField
