import Mumford.PolynomialQuotientsOn

/-! The coefficient ring of everywhere-defined rational expressions on a
fixed parameter domain. -/

namespace Mumford.PolynomialQuotientsOn

noncomputable section

variable {ι X : Type*}

def polynomialQuotientRing (a : X → ι → ℂ) : Subring (X → ℂ) where
  carrier := { f | IsPolynomialQuotient a f }
  zero_mem' := IsPolynomialQuotient.const 0
  one_mem' := IsPolynomialQuotient.const 1
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  neg_mem' hf := hf.neg

def quotientEvaluation (a : X → ι → ℂ) (x : X) : polynomialQuotientRing a →+* ℂ :=
  (Pi.evalRingHom (fun _ : X => ℂ) x).comp (polynomialQuotientRing a).subtype

@[simp] theorem quotientEvaluation_apply (a : X → ι → ℂ) (x : X) (f : polynomialQuotientRing a) :
    quotientEvaluation a x f = f.val x := rfl

def quotientUnit (a : X → ι → ℂ) (f : polynomialQuotientRing a)
    (hf : ∀ x, f.val x ≠ 0) : (polynomialQuotientRing a)ˣ where
  val := f
  inv := ⟨fun x => (f.val x)⁻¹, f.property.inv hf⟩
  val_inv := Subtype.ext (funext fun x => mul_inv_cancel₀ (hf x))
  inv_val := Subtype.ext (funext fun x => inv_mul_cancel₀ (hf x))

/-- A family of homomorphisms with rational coordinates yields one ring
homomorphism to the coordinate functions on the parameter domain. -/
def liftQuotientEvaluation {A : Type*} [CommRing A] (a : X → ι → ℂ)
    (e : X → A →+* ℂ) (he : ∀ c : A, IsPolynomialQuotient a (fun x => e x c)) :
    A →+* polynomialQuotientRing a where
  toFun c := ⟨fun x => e x c, he c⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (e x))
  map_one' := Subtype.ext (funext fun x => map_one (e x))
  map_add' c d := Subtype.ext (funext fun x => map_add (e x) c d)
  map_mul' c d := Subtype.ext (funext fun x => map_mul (e x) c d)

@[simp] theorem quotientEvaluation_lift {A : Type*} [CommRing A] (a : X → ι → ℂ)
    (e : X → A →+* ℂ) (he : ∀ c : A, IsPolynomialQuotient a (fun x => e x c))
    (x : X) (c : A) :
    quotientEvaluation a x (liftQuotientEvaluation a e he c) = e x c := rfl

#print axioms quotientUnit
#print axioms liftQuotientEvaluation

end

end Mumford.PolynomialQuotientsOn

