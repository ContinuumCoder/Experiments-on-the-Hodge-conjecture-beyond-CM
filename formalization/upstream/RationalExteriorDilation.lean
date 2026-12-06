import MumfordUpstream.AffineExteriorDilation
import MumfordUpstream.LocalizedFormNoPoles

/-! Positive-degree rational exterior forms which are regular at height one
and invariant under scalar dilation vanish. -/

namespace MumfordUpstream.RationalExteriorDilation

open CategoryTheory MvPolynomial
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open MumfordUpstream.AffinePolynomialDilation MumfordUpstream.AffineExteriorDilation
open MumfordUpstream.LocalizedFormNoPoles

noncomputable section

set_option maxHeartbeats 400000

variable {ι : Type}

local notation "A" => MvPolynomial ι ℂ
local notation "K" => FractionRing (MvPolynomial ι ℂ)

private theorem dilation_comp (r s : ℂ) :
    (dilation (ι := ι) r).comp (dilation s) = dilation (s * r) := by
  apply MvPolynomial.algHom_ext
  intro i
  change dilation r (dilation s (X i : A)) = dilation (s * r) (X i : A)
  rw [dilation_X, map_mul, dilation_X, dilation_X]
  have h : dilation r (C s : A) = C s := (dilation (ι := ι) r).commutes s
  rw [h, ← mul_assoc, ← map_mul (C : ℂ →+* A)]

private theorem dilation_one : dilation (ι := ι) 1 = AlgHom.id ℂ A := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

private theorem dilation_injective : Function.Injective (dilation (ι := ι) 2) := by
  intro a b h
  have hmap := congrArg (dilation (ι := ι) ((2 : ℂ)⁻¹)) h
  change ((dilation ((2 : ℂ)⁻¹)).comp (dilation 2)) a =
    ((dilation ((2 : ℂ)⁻¹)).comp (dilation 2)) b at hmap
  rw [dilation_comp, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), dilation_one] at hmap
  exact hmap

abbrev fractionAlgebra (ι : Type) := CommAlgCat.of ℂ (FractionRing (MvPolynomial ι ℂ))

def fractionInclusion (ι : Type) : polynomialAlgebra ι ⟶ fractionAlgebra ι :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)))

/-- Scalar doubling extends to the actual fraction field. -/
def fractionDilationAlg : K →ₐ[ℂ] K :=
  IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom ℂ A K).comp (dilation 2))
    ((IsFractionRing.injective A K).comp dilation_injective)

theorem fractionDilationAlg_algebraMap (a : A) :
    fractionDilationAlg (algebraMap A K a) = algebraMap A K (dilation 2 a) := by
  let g : A →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ A K).comp (dilation 2)
  let hg : Function.Injective g := (IsFractionRing.injective A K).comp dilation_injective
  exact IsFractionRing.lift_algebraMap (g := g.toRingHom) hg a

def fractionDilation (ι : Type) : fractionAlgebra ι ⟶ fractionAlgebra ι :=
  CommAlgCat.ofHom (fractionDilationAlg (ι := ι))

theorem fractionDilation_commutes (ι : Type) :
    fractionInclusion ι ≫ fractionDilation ι = dilationMap 2 ≫ fractionInclusion ι := by
  exact CommAlgCat.hom_ext (AlgHom.ext (fractionDilationAlg_algebraMap (ι := ι)))

variable [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
theorem formsMap_fractionInclusion_injective (k : ℕ) :
    Function.Injective (formsMap (fractionInclusion ι) k) := by
  classical
  let b := polynomialExteriorBasis (ι := ι) k
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis ℂ ι)
  let : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let f := Localization.coefficientExteriorMap ℂ A K k
  let hf : IsBaseChange K f := Localization.coefficientExteriorMap_isBaseChange ℂ A K k
  intro x y hxy
  have hm (x : Forms (polynomialAlgebra ι) k) : f x = formsMap (fractionInclusion ι) k x :=
    LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict A K k) x
  have h : f x = f y := (hm x).trans (hxy.trans (hm y).symm)
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply IsFractionRing.injective A K
  rw [← hf.basis_repr_comp_apply b, ← hf.basis_repr_comp_apply b, h]

/-- A genuine rational form with height-one regularity and invariant
pullback under degree-two dilation has to vanish. -/
theorem fractionForm_eq_zero_of_regular_of_dilation (k : ℕ) (hk : 0 < k)
    (ω : Forms (fractionAlgebra ι) k)
    (hω : formsMap (fractionDilation ι) k ω = ω)
    (hreg : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 →
      ∃ v : Forms (CommAlgCat.of ℂ (Localization.AtPrime P)) k,
        formsMap (CommAlgCat.ofHom (primeLocalizationToFraction (L := K) P)) k v = ω) :
    ω = 0 := by
  obtain ⟨v,hv⟩ := exists_form_of_regular_at_heightOne
    (KaehlerDifferential.mvPolynomialBasis ℂ ι) k ω hreg
  change formsMap (fractionInclusion ι) k v = ω at hv
  have hvinv : formsMap (dilationMap 2) k v = v := by
    apply formsMap_fractionInclusion_injective k
    rw [← formsMap_comp, ← fractionDilation_commutes, formsMap_comp, hv, hω]
  rw [positiveForm_eq_zero_of_dilation k hk v hvinv, map_zero] at hv
  exact hv.symm

#print axioms fractionForm_eq_zero_of_regular_of_dilation

end
end MumfordUpstream.RationalExteriorDilation
