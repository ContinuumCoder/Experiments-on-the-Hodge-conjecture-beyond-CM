import MumfordUpstream.CubicBranchCertifiedZariski
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The cubic's branch-parameter open gives an affine curve with only
finitely many deleted parameters after every power reparametrization. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.ConstructibleAnalyticAvoidance

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev putParameter (p : IncidenceIndex → ℂ) (l : ℂ) : CubicBranchParameter :=
  Sum.elim p (fun _ => l)

private abbrev JointBranchPolynomial := MvPolynomial CubicBranchParameterIndex ℂ

private def branchSpecialization (l : ℂ) : JointBranchPolynomial →+* MvPolynomial IncidenceIndex ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ => MvPolynomial.C l))

private def parameterSpecialization (p : IncidenceIndex → ℂ) : JointBranchPolynomial →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (Sum.elim (fun i => Polynomial.C (p i)) (fun _ => Polynomial.X))

private theorem eval_branchSpecialization (p : IncidenceIndex → ℂ) (l : ℂ) (f : JointBranchPolynomial) :
    eval p (branchSpecialization l f) = eval (putParameter p l) f := by
  have h : (eval p).comp (branchSpecialization l) = eval (putParameter p l) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [branchSpecialization]
    · intro j
      cases j <;> simp [branchSpecialization, putParameter]
  exact DFunLike.congr_fun h f

private theorem eval_parameterSpecialization (p : IncidenceIndex → ℂ) (l : ℂ) (f : JointBranchPolynomial) :
    (parameterSpecialization p f).eval l = eval (putParameter p l) f := by
  have h : (Polynomial.evalRingHom l).comp (parameterSpecialization p) = eval (putParameter p l) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [parameterSpecialization]
    · intro j
      cases j <;> simp [parameterSpecialization, putParameter]
  exact DFunLike.congr_fun h f

/-- A nonempty polynomial open of the joint branch and parameter space
gives a nonempty branch open and a cofinite good parameter set for all
positive integer powers `c ↦ c^m`. The finite set also deletes `c = 0`. -/
theorem branchSpecialization_cofinite_power (f : JointBranchPolynomial) (hf : f ≠ 0) :
    ∃ g : MvPolynomial IncidenceIndex ℂ, g ≠ 0 ∧ ∀ p : IncidenceIndex → ℂ, eval p g ≠ 0 →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        c ≠ 0 ∧ eval (putParameter p (c ^ m)) f ≠ 0 := by
  classical
  obtain ⟨t,_,ht⟩ := exists_nonzero_evaluation_in_open f hf (U := univ) isOpen_univ univ_nonempty
  let p₀ : IncidenceIndex → ℂ := t ∘ Sum.inl
  let l₀ : ℂ := t (.inr ())
  have ht₀ : putParameter p₀ l₀ = t := by
    funext j
    rcases j with j | ⟨⟩ <;> rfl
  refine ⟨branchSpecialization l₀ f, ?_, ?_⟩
  · intro h
    apply ht
    rw [← ht₀, ← eval_branchSpecialization, h, map_zero]
  · intro p hp m hm
    let Q := (parameterSpecialization p f).comp ((Polynomial.X : Polynomial ℂ) ^ m)
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq l₀ hm
    have hQ : Q ≠ 0 := by
      intro h
      apply hp
      rw [eval_branchSpecialization, ← eval_parameterSpecialization, ← hd]
      simpa only [Q, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] using
        congrArg (Polynomial.eval d) h
    refine ⟨{0} ∪ (Q.roots.toFinset : Set ℂ), (finite_singleton 0).union (Q.roots.toFinset.finite_toSet), ?_⟩
    intro c hc
    refine ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr ?_)⟩
    change c ∈ Q.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    change Q.eval c = 0
    simpa only [Q, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, eval_parameterSpecialization] using h

/-- For a nonempty open of the ordered eight-point configurations, the
actual fixed-parameter cubic has the two prescribed, Newton-certified
singularities away from finitely many values of `c`, for every `m > 0`. -/
theorem exists_branchOpen_cofinite_fixedCubic :
    ∃ g : MvPolynomial IncidenceIndex ℂ, g ≠ 0 ∧ ∀ p : IncidenceIndex → ℂ, eval p g ≠ 0 →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let t := putParameter p (c ^ m)
        c ≠ 0 ∧ Function.Injective p ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨f,hf,hOpen⟩ := exists_absolute_branchTwoSection_Newton_principalOpen
  obtain ⟨g,hg,hpass⟩ := branchSpecialization_cofinite_power f hf
  refine ⟨g,hg,fun p hp m hm => ?_⟩
  obtain ⟨bad,hfin,hbad⟩ := hpass p hp m hm
  exact ⟨bad,hfin,fun c hc => ⟨(hbad c hc).1,hOpen _ (hbad c hc).2⟩⟩

#print axioms branchSpecialization_cofinite_power
#print axioms exists_branchOpen_cofinite_fixedCubic

end

end MumfordUpstream.CubicAmbientTopology
