import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Basic

/-! Rational expressions on a subset of complex affine space, with one
polynomial denominator nonzero throughout the given domain. -/

namespace Mumford.PolynomialQuotientsOn

open MvPolynomial

noncomputable section

variable {ι X Y : Type*}

def IsPolynomialQuotient (a : X → ι → ℂ) (f : X → ℂ) : Prop :=
  ∃ p q : MvPolynomial ι ℂ, ∀ x, eval (a x) q ≠ 0 ∧ f x = eval (a x) p / eval (a x) q

variable {a : X → ι → ℂ}

theorem IsPolynomialQuotient.polynomial (p : MvPolynomial ι ℂ) :
    IsPolynomialQuotient a (fun x => eval (a x) p) :=
  ⟨p,1,fun x => by simp⟩

theorem IsPolynomialQuotient.const (c : ℂ) :
    IsPolynomialQuotient a (fun _ => c) := by
  simpa only [eval_C] using IsPolynomialQuotient.polynomial (a := a) (C c)

theorem IsPolynomialQuotient.add {f g : X → ℂ}
    (hf : IsPolynomialQuotient a f) (hg : IsPolynomialQuotient a g) :
    IsPolynomialQuotient a (fun x => f x + g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*s+q*r,q*s,fun x => ?_⟩
  rcases hp x with ⟨hq,he⟩
  rcases hr x with ⟨hs,hE⟩
  simp only [map_add,map_mul,he,hE]
  exact ⟨mul_ne_zero hq hs,div_add_div _ _ hq hs⟩

theorem IsPolynomialQuotient.mul {f g : X → ℂ}
    (hf : IsPolynomialQuotient a f) (hg : IsPolynomialQuotient a g) :
    IsPolynomialQuotient a (fun x => f x * g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*r,q*s,fun x => ?_⟩
  rcases hp x with ⟨hq,he⟩
  rcases hr x with ⟨hs,hE⟩
  simp only [map_mul,he,hE]
  exact ⟨mul_ne_zero hq hs,div_mul_div_comm _ _ _ _⟩

theorem IsPolynomialQuotient.neg {f : X → ℂ} (hf : IsPolynomialQuotient a f) :
    IsPolynomialQuotient a (fun x => -f x) := by
  obtain ⟨p,q,hp⟩ := hf
  exact ⟨-p,q,fun x => ⟨(hp x).1,by simp only [(hp x).2,map_neg,neg_div]⟩⟩

theorem IsPolynomialQuotient.sub {f g : X → ℂ}
    (hf : IsPolynomialQuotient a f) (hg : IsPolynomialQuotient a g) :
    IsPolynomialQuotient a (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsPolynomialQuotient.inv {f : X → ℂ}
    (hf : IsPolynomialQuotient a f) (h : ∀ x, f x ≠ 0) :
    IsPolynomialQuotient a (fun x => (f x)⁻¹) := by
  obtain ⟨p,q,hp⟩ := hf
  refine ⟨q,p,fun x => ?_⟩
  have hp' : eval (a x) p ≠ 0 := fun hz => h x (by rw [(hp x).2,hz,zero_div])
  exact ⟨hp',by simp only [(hp x).2,inv_div]⟩

theorem IsPolynomialQuotient.div {f g : X → ℂ}
    (hf : IsPolynomialQuotient a f) (hg : IsPolynomialQuotient a g) (h : ∀ x, g x ≠ 0) :
    IsPolynomialQuotient a (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

theorem IsPolynomialQuotient.comp {f : X → ℂ} (hf : IsPolynomialQuotient a f) (g : Y → X) :
    IsPolynomialQuotient (a ∘ g) (f ∘ g) := by
  obtain ⟨p,q,hp⟩ := hf
  exact ⟨p,q,fun y => hp (g y)⟩

theorem IsPolynomialQuotient.finsetProd {κ : Type*} (s : Finset κ) (f : κ → X → ℂ)
    (h : ∀ k ∈ s, IsPolynomialQuotient a (f k)) :
    IsPolynomialQuotient a (fun x => ∏ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using IsPolynomialQuotient.const (a := a) 1
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem IsPolynomialQuotient.nonzero_iff_polynomial {f : X → ℂ}
    (h : IsPolynomialQuotient a f) : ∃ p : MvPolynomial ι ℂ, ∀ x, f x ≠ 0 ↔ eval (a x) p ≠ 0 := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨p,fun x => ?_⟩
  rw [(hp x).2,div_ne_zero_iff]
  exact and_iff_left (hp x).1

/-- Specialization of every localization element remains a quotient
of polynomials if that is true before localization. -/
theorem localizedEvaluation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (e : X → S →+* ℂ)
    (h : ∀ r, IsPolynomialQuotient a (fun x => e x (algebraMap R S r))) (s : S) :
    IsPolynomialQuotient a (fun x => e x s) := by
  obtain ⟨r,m,rfl⟩ := IsLocalization.exists_mk'_eq M s
  have hm (x : X) : e x (algebraMap R S (m : R)) ≠ 0 :=
    ((IsLocalization.map_units S m).map (e x)).ne_zero
  have he (x : X) : e x (IsLocalization.mk' S r m) =
      e x (algebraMap R S r) / e x (algebraMap R S (m : R)) := by
    apply (eq_div_iff (hm x)).mpr
    simpa only [map_mul] using congrArg (e x) (IsLocalization.mk'_spec S r m)
  simpa only [he] using (h r).div (h (m : R)) hm

#print axioms localizedEvaluation

end

end Mumford.PolynomialQuotientsOn
