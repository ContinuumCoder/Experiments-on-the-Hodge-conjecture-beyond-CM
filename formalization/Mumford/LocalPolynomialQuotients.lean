import Mumford.PolynomialQuotientRing

/-! Rational expressions with denominators defined on a principal
neighborhood of a prescribed point. -/

namespace Mumford.PolynomialQuotientsOn

open MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {ι X : Type*} (a : X → ι → ℂ) (w : X)

def LocalPolynomialQuotient (f : X → ℂ) : Prop :=
  ∃ d : MvPolynomial ι ℂ, eval (a w) d ≠ 0 ∧
    IsPolynomialQuotient (fun x : {x : X // eval (a x) d ≠ 0} => a x.val)
      (fun x => f x.val)

namespace LocalPolynomialQuotient

variable {a w}

theorem of_global {f : X → ℂ} (hf : IsPolynomialQuotient a f) : LocalPolynomialQuotient a w f :=
  ⟨1,by simp,hf.comp Subtype.val⟩

theorem combined {f g : X → ℂ} (hf : LocalPolynomialQuotient a w f)
    (hg : LocalPolynomialQuotient a w g) :
    ∃ d : MvPolynomial ι ℂ, eval (a w) d ≠ 0 ∧
      IsPolynomialQuotient (fun x : {x : X // eval (a x) d ≠ 0} => a x.val)
        (fun x => f x.val) ∧
      IsPolynomialQuotient (fun x : {x : X // eval (a x) d ≠ 0} => a x.val)
        (fun x => g x.val) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he,hg⟩ := hg
  have h (x : X) (hx : eval (a x) (d * e) ≠ 0) :
      eval (a x) d ≠ 0 ∧ eval (a x) e ≠ 0 := by
    rwa [map_mul,mul_ne_zero_iff] at hx
  let D (x : {x : X // eval (a x) (d*e) ≠ 0}) : {x : X // eval (a x) d ≠ 0} :=
    ⟨x.val,(h x.val x.property).1⟩
  let E (x : {x : X // eval (a x) (d*e) ≠ 0}) : {x : X // eval (a x) e ≠ 0} :=
    ⟨x.val,(h x.val x.property).2⟩
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he, hf.comp D,hg.comp E⟩

theorem add {f g : X → ℂ} (hf : LocalPolynomialQuotient a w f)
    (hg : LocalPolynomialQuotient a w g) : LocalPolynomialQuotient a w (f+g) := by
  obtain ⟨d,hd,hf,hg⟩ := hf.combined hg
  exact ⟨d,hd,hf.add hg⟩

theorem mul {f g : X → ℂ} (hf : LocalPolynomialQuotient a w f)
    (hg : LocalPolynomialQuotient a w g) : LocalPolynomialQuotient a w (f*g) := by
  obtain ⟨d,hd,hf,hg⟩ := hf.combined hg
  exact ⟨d,hd,hf.mul hg⟩

theorem neg {f : X → ℂ} (hf : LocalPolynomialQuotient a w f) :
    LocalPolynomialQuotient a w (-f) := by
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨d,hd,hf.neg⟩

theorem exists_nonzero_open {f : X → ℂ} (hf : LocalPolynomialQuotient a w f) (hw : f w ≠ 0) :
    ∃ e : MvPolynomial ι ℂ, eval (a w) e ≠ 0 ∧ ∀ x, eval (a x) e ≠ 0 → f x ≠ 0 := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he⟩ := hf.nonzero_iff_polynomial
  have hw' := (he ⟨w,hd⟩).mp hw
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd hw',fun x hx => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  exact (he ⟨x,hx.1⟩).mpr hx.2

theorem inv {f : X → ℂ} (hf : LocalPolynomialQuotient a w f) (hw : f w ≠ 0) :
    LocalPolynomialQuotient a w (fun x => (f x)⁻¹) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he⟩ := hf.nonzero_iff_polynomial
  have hw' := (he ⟨w,hd⟩).mp hw
  have h (x : X) (hx : eval (a x) (d * e) ≠ 0) :
      eval (a x) d ≠ 0 ∧ eval (a x) e ≠ 0 := by
    rwa [map_mul,mul_ne_zero_iff] at hx
  let g (x : {x : X // eval (a x) (d*e) ≠ 0}) :
      {x : X // eval (a x) d ≠ 0} := ⟨x.val,(h x.val x.property).1⟩
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd hw',?_⟩
  exact (hf.comp g).inv (fun x => (he (g x)).mpr (h x.val x.property).2)

end LocalPolynomialQuotient

/-- Pointwise ring operations preserve rationality on a neighborhood. -/
def localPolynomialQuotientRing : Subring (X → ℂ) where
  carrier := {f | LocalPolynomialQuotient a w f}
  zero_mem' := LocalPolynomialQuotient.of_global (IsPolynomialQuotient.const 0)
  one_mem' := LocalPolynomialQuotient.of_global (IsPolynomialQuotient.const 1)
  add_mem' := LocalPolynomialQuotient.add
  mul_mem' := LocalPolynomialQuotient.mul
  neg_mem' := LocalPolynomialQuotient.neg

def localPolynomialQuotientEval (x : X) : localPolynomialQuotientRing a w →+* ℂ where
  toFun f := f.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def polynomialQuotientToLocal :
    polynomialQuotientRing a →+* localPolynomialQuotientRing a w :=
  Subring.inclusion (fun _ hf => LocalPolynomialQuotient.of_global hf)

def localPolynomialQuotientInv (f : localPolynomialQuotientRing a w) (hf : f.val w ≠ 0) :
    localPolynomialQuotientRing a w :=
  ⟨fun x => (f.val x)⁻¹, f.property.inv hf⟩

@[simp] theorem localPolynomialQuotientEval_inv (x : X)
    (f : localPolynomialQuotientRing a w) (hf : f.val w ≠ 0) :
    localPolynomialQuotientEval a w x (localPolynomialQuotientInv a w f hf) =
      (localPolynomialQuotientEval a w x f)⁻¹ := rfl

#print axioms LocalPolynomialQuotient.exists_nonzero_open

end
end Mumford.PolynomialQuotientsOn
