import MumfordUpstream.CubicBranchCertifiedZariski
import Mumford.CyclicPeriodConfigurationTangent

/-! The good branch configurations contain a nonempty principal open
of a slice with three marked points and the cubic parameter fixed. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Set
open Mumford.Cubic Mumford.CyclicPeriodField Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false

def fixedBranchSlice (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) : CubicBranchParameter :=
  Sum.elim (fromSlice a x) (fun _ => lambdaValue)

private def sliceVariable (a : Fin 3 → ℂ) (lambdaValue : ℂ) :
    CubicBranchParameterIndex → MvPolynomial (Fin 5) ℂ
  | .inl i => Sum.elim (fun j => C (a j)) X (branchIndexSplit i)
  | .inr _ => C lambdaValue

def restrictBranchPolynomialToSlice (a : Fin 3 → ℂ) (lambdaValue : ℂ) :
    MvPolynomial CubicBranchParameterIndex ℂ →+* MvPolynomial (Fin 5) ℂ :=
  eval₂Hom C (sliceVariable a lambdaValue)

theorem eval_restrictBranchPolynomialToSlice (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ)
    (d : MvPolynomial CubicBranchParameterIndex ℂ) :
    eval x (restrictBranchPolynomialToSlice a lambdaValue d) = eval (fixedBranchSlice a lambdaValue x) d := by
  have he : (eval x).comp (restrictBranchPolynomialToSlice a lambdaValue) = eval (fixedBranchSlice a lambdaValue x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [restrictBranchPolynomialToSlice]
    · intro i
      rcases i with i | i
      · cases h : branchIndexSplit i with
        | inl j => simp [restrictBranchPolynomialToSlice,sliceVariable,fixedBranchSlice,fromSlice,h]
        | inr j => simp [restrictBranchPolynomialToSlice,sliceVariable,fixedBranchSlice,fromSlice,h]
      · simp [restrictBranchPolynomialToSlice,sliceVariable,fixedBranchSlice]
  exact RingHom.congr_fun he d

/-- The Newton and exact Jacobian locus meets every nonempty principal
open on a five-dimensional slice with fixed cubic parameter. -/
theorem exists_fixedBranchSlice_principalOpen_with_polynomial
    (extra : MvPolynomial CubicBranchParameterIndex ℂ) (hextra : extra ≠ 0) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (d : MvPolynomial (Fin 5) ℂ) (x₀ : Fin 5 → ℂ),
      eval x₀ d ≠ 0 ∧ ∀ x : Fin 5 → ℂ, eval x d ≠ 0 →
        let t := fixedBranchSlice a lambdaValue x
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          Set.range (movingSectionAmbientPoint t.rows t.gamma) ∧ eval t extra ≠ 0 := by
  obtain ⟨d,hd,hgood⟩ := exists_absolute_branchTwoSection_Newton_principalOpen
  have ht : ∃ t : CubicBranchParameter, eval t (d * extra) ≠ 0 := by
    by_contra h
    apply mul_ne_zero hd hextra
    apply MvPolynomial.funext
    intro t
    rw [map_zero]
    by_contra ht
    exact h ⟨t,ht⟩
  obtain ⟨t,ht⟩ := ht
  let a := t.points ∘ fixedBranchIndex
  let x := t.points ∘ movingBranchIndex
  let q := restrictBranchPolynomialToSlice a t.gamma (d * extra)
  have hT : fixedBranchSlice a t.gamma x = t := by
    funext i
    rcases i with i | ⟨⟩
    · change fromSlice (t.points ∘ fixedBranchIndex) (t.points ∘ movingBranchIndex) i = t.points i
      rw [fromSlice_extract]
    · rfl
  refine ⟨a,t.gamma,q,x,?_,?_⟩
  · rw [eval_restrictBranchPolynomialToSlice,hT]
    exact ht
  · intro u hu
    rw [eval_restrictBranchPolynomialToSlice,map_mul,mul_ne_zero_iff] at hu
    obtain ⟨hinj,hcert,hJac⟩ := hgood _ hu.1
    exact ⟨hinj,hcert,hJac,hu.2⟩

/-- A genuine five-dimensional configuration slice meets the joint
Newton and exact global Jacobian open, with fixed cubic parameter. -/
theorem exists_fixedBranchSlice_principalOpen :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (d : MvPolynomial (Fin 5) ℂ) (x₀ : Fin 5 → ℂ),
      eval x₀ d ≠ 0 ∧ ∀ x : Fin 5 → ℂ, eval x d ≠ 0 →
        let t := fixedBranchSlice a lambdaValue x
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          Set.range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨a,lambdaValue,d,x₀,hx₀,hgood⟩ :=
    exists_fixedBranchSlice_principalOpen_with_polynomial 1 one_ne_zero
  exact ⟨a,lambdaValue,d,x₀,hx₀,fun x hx =>
    ⟨(hgood x hx).1,(hgood x hx).2.1,(hgood x hx).2.2.1⟩⟩

/-- An optional additional principal open of the branch-parameter space. -/
abbrev PeriodBranchRestriction := Option { d : MvPolynomial CubicBranchParameterIndex ℂ // d ≠ 0 }

def PeriodBranchRestriction.polynomial (r : PeriodBranchRestriction) :
    MvPolynomial CubicBranchParameterIndex ℂ :=
  r.elim 1 Subtype.val

theorem PeriodBranchRestriction.polynomial_ne_zero (r : PeriodBranchRestriction) :
    r.polynomial ≠ 0 := by
  cases r with
  | none => exact one_ne_zero
  | some d => exact d.property

def PeriodBranchRestriction.certifies (r : PeriodBranchRestriction) (t : CubicBranchParameter) : Prop :=
  match r with
  | none => t.toPlaneParameter ∈ certifiedCubicPlaneParameters
  | some d => t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧ eval t d.val ≠ 0

theorem PeriodBranchRestriction.certifies_of_eval (r : PeriodBranchRestriction) (t : CubicBranchParameter)
    (hCert : t.toPlaneParameter ∈ certifiedCubicPlaneParameters) (hEval : eval t r.polynomial ≠ 0) :
    r.certifies t := by
  cases r with
  | none => exact hCert
  | some d => exact ⟨hCert,hEval⟩

#print axioms exists_fixedBranchSlice_principalOpen_with_polynomial
#print axioms exists_fixedBranchSlice_principalOpen

end

end MumfordUpstream.CubicAmbientTopology
