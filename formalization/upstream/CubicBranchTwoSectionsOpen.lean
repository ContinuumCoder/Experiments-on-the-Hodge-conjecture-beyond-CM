import MumfordUpstream.CubicCertifiedOpen
import MumfordUpstream.CubicBranchJacobianIncidence

/-! The actual branch-point family has precisely its two prescribed
projective Jacobian points over a nonempty Zariski-open subset of the
certified chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def CubicBranchParameter.toPlaneParameter (t : CubicBranchParameter) : CubicPlaneParameter :=
  (t.rows.entries,t.gamma)

private theorem continuous_branchEvaluation (i : CubicBranchParameterIndex) :
    Continuous (fun t : CubicBranchParameter => t i) := continuous_apply i

private theorem continuousAt_branchToPlane (t : CubicBranchParameter) (h : Function.Injective t.points) :
    ContinuousAt CubicBranchParameter.toPlaneParameter t := by
  have hp : Continuous (fun t : CubicBranchParameter => t.points) :=
    continuous_pi fun i => continuous_branchEvaluation (.inl i)
  have hR : ContinuousAt (fun t : CubicBranchParameter => t.rows.entries) t := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (branchPlaneRows_entry_continuousAt t.points (h.comp Sum.inl_injective) i j).comp hp.continuousAt
  exact hR.prodMk (continuous_branchEvaluation (.inr ())).continuousAt

private def distinctBranchParameters : Set CubicBranchParameter :=
  {t | Function.Injective t.points}

private theorem isOpen_distinctBranchParameters : IsOpen distinctBranchParameters := by
  let I := {jk : IncidenceIndex × IncidenceIndex // jk.1 ≠ jk.2}
  let V (jk : I) : Set CubicBranchParameter :=
    {t | t (.inl jk.val.1) ≠ t (.inl jk.val.2)}
  have h : distinctBranchParameters = ⋂ jk, V jk := by
    ext t
    simp only [distinctBranchParameters,mem_ofPred_eq,mem_iInter]
    constructor
    · intro ht j he
      exact j.property (ht he)
    · intro ht i j he
      by_contra hne
      exact ht ⟨(i,j),hne⟩ he
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_ne_fun (continuous_branchEvaluation (.inl j.val.1)) (continuous_branchEvaluation (.inl j.val.2))

def cubicWitnessBranchParameter : CubicBranchParameter :=
  Sum.elim (witnessPoint ℂ) (fun _ => 8)

theorem cubicWitnessBranchParameter_toPlane :
    cubicWitnessBranchParameter.toPlaneParameter = cubicWitnessPlaneParameter := by
  apply Prod.ext
  · exact congrArg PlaneRows.entries (branchPlaneRows_witness (K := ℂ))
  · rfl

/-- The witness has an ordinary complex neighborhood in the eight-point
parameter space where the actual Jacobian locus consists of the sections. -/
theorem exists_open_branchTwoSectionNeighborhood :
    ∃ U : Set CubicBranchParameter, IsOpen U ∧ cubicWitnessBranchParameter ∈ U ∧
      ∀ t ∈ U, Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) ⊆
          range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨S,hS,hW,hGood⟩ :=
    witness_has_certified_twoSection_neighborhood cubicWitnessPlaneParameter_mem_certified
  let V : Set CubicPlaneParameter := Subtype.val '' S
  have hV : IsOpen V := isOpen_certifiedCubicPlaneParameters.isOpenMap_subtype_val _ hS
  let U := distinctBranchParameters ∩ CubicBranchParameter.toPlaneParameter ⁻¹' V
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact inter_mem (isOpen_distinctBranchParameters.mem_nhds ht.1)
      ((continuousAt_branchToPlane t ht.1).tendsto (hV.mem_nhds ht.2))
  have hWU : cubicWitnessBranchParameter ∈ U := by
    refine ⟨witnessPoint_injective,?_⟩
    rw [Set.mem_preimage,cubicWitnessBranchParameter_toPlane]
    exact ⟨_,hW,rfl⟩
  refine ⟨U,hU,hWU,fun t ht => ⟨ht.1,?_⟩⟩
  obtain ⟨q,hq,hEq⟩ := ht.2
  have hC : t.toPlaneParameter ∈ certifiedCubicPlaneParameters := hEq ▸ q.property
  have hJ := hGood q hq
  rw [hEq] at hJ
  exact ⟨hC,hJ⟩

/-- A nonempty Zariski-open part of the certified branch chart has exactly
the prescribed two-section projective Jacobian locus. -/
theorem exists_branchTwoSection_principalOpen :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      (∃ t : CubicBranchParameter, Function.Injective t.points ∧
        t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧ eval t d ≠ 0) ∧
      ∀ t : CubicBranchParameter, Function.Injective t.points →
        t.toPlaneParameter ∈ certifiedCubicPlaneParameters → eval t d ≠ 0 →
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨U,hU,hW,hGood⟩ := exists_open_branchTwoSectionNeighborhood
  obtain ⟨d,hd,⟨t,ht,hd'⟩,hJ⟩ := branch_extraJacobian_excluded_on_principalOpen hU ⟨_,hW⟩
    (fun t ht => by
      obtain ⟨hp,⟨h₀,h₁,hA,_,_⟩,_⟩ := hGood t ht
      exact ⟨hp.comp Sum.inl_injective,h₀,h₁,hA⟩)
    (fun t ht => (hGood t ht).2.2)
  refine ⟨d,hd,⟨t,(hGood t ht).1,(hGood t ht).2.1,hd'⟩,fun t ht hC hdt => ?_⟩
  obtain ⟨h₀,h₁,hA,_,_⟩ := hC
  exact hJ t hdt (ht.comp Sum.inl_injective) h₀ h₁ hA

/-- The product of all differences of distinct ordered branch coordinates. -/
def distinctBranchPolynomial : MvPolynomial CubicBranchParameterIndex ℂ :=
  ∏ i : IncidenceIndex, ∏ j ∈ Finset.univ.erase i, (X (.inl i) - X (.inl j))

theorem eval_distinctBranchPolynomial_ne_zero_iff (t : CubicBranchParameter) :
    eval t distinctBranchPolynomial ≠ 0 ↔ Function.Injective t.points := by
  rw [distinctBranchPolynomial, map_prod]
  constructor
  · intro h i j hEq
    by_contra hne
    have h₀ := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
    rw [map_prod] at h₀
    have h₁ := Finset.prod_ne_zero_iff.mp h₀ j
      (Finset.mem_erase.mpr ⟨fun he => hne he.symm,Finset.mem_univ j⟩)
    simp only [map_sub,eval_X] at h₁
    exact h₁ (sub_eq_zero.mpr hEq)
  · intro h
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simp only [map_sub,eval_X]
    exact sub_ne_zero.mpr (fun hEq => (Finset.ne_of_mem_erase hj) (h hEq).symm)

/-- Over an absolute nonempty principal open of the eight-point parameter
space the branch points are distinct and the Jacobian locus consists of the
two sections. The open meets the Newton-certified chart. -/
theorem exists_absolute_branchTwoSection_principalOpen :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      (∃ t : CubicBranchParameter, t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧ eval t d ≠ 0) ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 → Function.Injective t.points ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨U,hU,hW,hGood⟩ := exists_open_branchTwoSectionNeighborhood
  obtain ⟨d,hd,⟨t,ht,hd'⟩,hJ⟩ := branch_extraJacobian_excluded_on_principalOpen hU ⟨_,hW⟩
    (fun t ht => by
      have hP := (hGood t ht).1
      exact ⟨hP.comp Sum.inl_injective,branchPlaneRows_chart_pivots t.points hP t.gamma⟩)
    (fun t ht => (hGood t ht).2.2)
  let q := d * distinctBranchPolynomial
  have hΔ : eval t distinctBranchPolynomial ≠ 0 :=
    (eval_distinctBranchPolynomial_ne_zero_iff t).mpr (hGood t ht).1
  have hq : eval t q ≠ 0 := by
    change eval t (d * distinctBranchPolynomial) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hd' hΔ
  refine ⟨q,fun he => hq (by rw [he,map_zero]),⟨t,(hGood t ht).2.1,hq⟩,fun t ht => ?_⟩
  change eval t (d * distinctBranchPolynomial) ≠ 0 at ht
  rw [map_mul] at ht
  have h1 : eval t d ≠ 0 := (mul_ne_zero_iff.mp ht).1
  have h2 : eval t distinctBranchPolynomial ≠ 0 := (mul_ne_zero_iff.mp ht).2
  have hp := (eval_distinctBranchPolynomial_ne_zero_iff t).mp h2
  obtain ⟨h₀,h₁,hA⟩ := branchPlaneRows_chart_pivots t.points hp t.gamma
  exact ⟨hp,hJ t h1 (hp.comp Sum.inl_injective) h₀ h₁ hA⟩

#print axioms exists_open_branchTwoSectionNeighborhood
#print axioms exists_branchTwoSection_principalOpen
#print axioms exists_absolute_branchTwoSection_principalOpen

end

end MumfordUpstream.CubicAmbientTopology
