import MumfordUpstream.AffinePolynomialDilation
import OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! A positive-degree polynomial exterior form on affine space is zero
if it is invariant under the pullback of scalar doubling. -/

namespace MumfordUpstream.AffineExteriorDilation

open CategoryTheory MvPolynomial
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.AffinePolynomialDilation
open scoped BigOperators

noncomputable section

variable {ι : Type}

abbrev polynomialAlgebra (ι : Type) : CommAlgCat ℂ :=
  CommAlgCat.of ℂ (MvPolynomial ι ℂ)

def dilationMap (r : ℂ) : polynomialAlgebra ι ⟶ polynomialAlgebra ι :=
  CommAlgCat.ofHom (dilation r)

private theorem dilation_oneForm (r : ℂ) (i : ι) :
    oneFormsMap (dilationMap r) (KaehlerDifferential.mvPolynomialBasis ℂ ι i) =
      (C r : MvPolynomial ι ℂ) • KaehlerDifferential.mvPolynomialBasis ℂ ι i := by
  rw [KaehlerDifferential.mvPolynomialBasis_apply, oneFormsMap_D]
  change KaehlerDifferential.D ℂ (MvPolynomial ι ℂ) (dilation r (X i)) = _
  rw [dilation_X]
  rw [← smul_eq_C_mul, ← algebraMap_eq, algebraMap_smul]
  exact (KaehlerDifferential.D ℂ (MvPolynomial ι ℂ)).map_smul r (X i)

variable [LinearOrder ι]

def polynomialExteriorBasis (k : ℕ) :
    Module.Basis (Set.powersetCard ι k) (MvPolynomial ι ℂ) (Forms (polynomialAlgebra ι) k) :=
  (KaehlerDifferential.mvPolynomialBasis ℂ ι).exteriorPower k

private theorem dilation_basis (r : ℂ) (k : ℕ) (j : Set.powersetCard ι k) :
    formsMap (dilationMap r) k (polynomialExteriorBasis k j) =
      (C (r ^ k) : MvPolynomial ι ℂ) • polynomialExteriorBasis k j := by
  let v : Fin k → OneForms ℂ (polynomialAlgebra ι) :=
    KaehlerDifferential.mvPolynomialBasis ℂ ι ∘ Set.powersetCard.ofFinEmbEquiv.symm j
  have hv : polynomialExteriorBasis k j = exteriorPower.ιMulti (polynomialAlgebra ι) k v :=
    exteriorPower.basis_apply _ _ _ _
  rw [hv, formsMap_mk]
  have h : (fun i => oneFormsMap (dilationMap r) (v i)) =
      (fun i => (C r : MvPolynomial ι ℂ) • v i) := by
    funext i
    exact dilation_oneForm r (Set.powersetCard.ofFinEmbEquiv.symm j i)
  rw [h]
  have hw := (exteriorPower.ιMulti (polynomialAlgebra ι) k).map_smul_univ
    (fun _ => (C r : polynomialAlgebra ι)) v
  rw [hw]
  simp

variable [Fintype ι]

omit [LinearOrder ι] [Fintype ι] in
private theorem dilation_form_smul (r : ℂ) (k : ℕ) (a : MvPolynomial ι ℂ)
    (ω : Forms (polynomialAlgebra ι) k) :
    formsMap (dilationMap r) k (a • ω) = (dilation r a) • formsMap (dilationMap r) k ω :=
  formsMap_smul (dilationMap r) k a ω

theorem coeff_dilationForm (r : ℂ) (k : ℕ) (ω : Forms (polynomialAlgebra ι) k)
    (j : Set.powersetCard ι k) :
    (polynomialExteriorBasis k).repr (formsMap (dilationMap r) k ω) j =
      C (r ^ k) * dilation r ((polynomialExteriorBasis k).repr ω j) := by
  classical
  let b := polynomialExteriorBasis (ι := ι) k
  change b.repr (formsMap (dilationMap r) k ω) j =
    C (r ^ k) * dilation r (b.repr ω j)
  nth_rw 1 [← b.sum_repr ω]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  have hs (i : Set.powersetCard ι k) :
      b.repr (formsMap (dilationMap r) k (b.repr ω i • b i)) j =
        if i = j then dilation r (b.repr ω i) * C (r ^ k) else 0 := by
    rw [dilation_form_smul]
    change b.repr (dilation r (b.repr ω i) • formsMap (dilationMap r) k
      (polynomialExteriorBasis k i)) j = _
    rw [dilation_basis, ← show b i = polynomialExteriorBasis k i from rfl]
    by_cases hij : i = j
    · subst j
      simp [smul_smul, smul_eq_mul]
    · simp [smul_smul, smul_eq_mul, hij, Ne.symm hij]
  simp_rw [hs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm _ _

theorem positiveForm_eq_zero_of_dilation (k : ℕ) (hk : 0 < k)
    (ω : Forms (polynomialAlgebra ι) k) (hω : formsMap (dilationMap 2) k ω = ω) : ω = 0 := by
  classical
  let e := (polynomialExteriorBasis (ι := ι) k).repr
  have h0 : e (0 : Forms (polynomialAlgebra ι) k) = (0 : Set.powersetCard ι k →₀ MvPolynomial ι ℂ) :=
    e.map_zero
  apply e.injective
  rw [h0]
  apply Finsupp.ext
  intro j
  change (polynomialExteriorBasis k).repr ω j = 0
  have h := coeff_dilationForm 2 k ω j
  rw [hω] at h
  exact eq_zero_of_dilationWeight k hk ((polynomialExteriorBasis k).repr ω j) h.symm

#print axioms positiveForm_eq_zero_of_dilation

end
end MumfordUpstream.AffineExteriorDilation
