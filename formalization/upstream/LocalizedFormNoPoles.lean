import MumfordUpstream.HeightOneNoPoles
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality

/-! A form in the exterior powers of the fraction field differentials
extends on a factorial affine if it has no pole on any height-one prime. -/

namespace MumfordUpstream.LocalizedFormNoPoles

open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open scoped BigOperators

noncomputable section

variable {R K M N ι : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower R K N]
  [Fintype ι]

/-- An element in a base change of a finite free module comes from the
original module if it has a local denominator outside every height-one prime. -/
theorem exists_preimage_of_regular_at_heightOne (f : M →ₗ[R] N)
    (hf : IsBaseChange K f) (b : Module.Basis ι R M) (v : N)
    (hv : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      ∃ (m : M) (d : R), d ∉ P ∧ algebraMap R K d • v = f m) :
    ∃ m, f m = v := by
  classical
  let c := hf.basis b
  have hcoeff (i : ι) : IsLocalization.IsInteger R (c.repr v i) := by
    apply HeightOneNoPoles.isInteger_of_regular_at_heightOne
    intro P hP hheight
    obtain ⟨m,d,hd,h⟩ := hv P hheight
    refine ⟨b.repr m i,d,hd,?_⟩
    have he := congrArg (fun x : N => c.repr x i) h
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    rw [mul_comm]
    exact he.trans (hf.basis_repr_comp_apply b m i)
  choose a ha using hcoeff
  use ∑ i, a i • b i
  rw [map_sum]
  calc
    (∑ i, f (a i • b i)) = ∑ i, c.repr v i • c i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, ← hf.basis_apply b i, ← algebraMap_smul K, ha]
    _ = v := c.sum_repr v

#print axioms exists_preimage_of_regular_at_heightOne

section Forms

open CategoryTheory
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [Field L] [Algebra A L] [IsFractionRing A L]
  [Algebra ℂ A] [Algebra ℂ L] [IsScalarTower ℂ A L]

omit [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  [Algebra ℂ A] [Algebra ℂ L] [IsScalarTower ℂ A L] in
private theorem primeComplement_unit (P : Ideal A) [P.IsPrime] (a : P.primeCompl) :
    IsUnit (algebraMap A L a) :=
  isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => a.2 (h ▸ P.zero_mem))))

/-- The canonical complex-algebra map from a prime localization to
the same fraction field. -/
def primeLocalizationToFraction (P : Ideal A) [P.IsPrime] :
    Localization.AtPrime P →ₐ[ℂ] L where
  toRingHom := IsLocalization.lift (primeComplement_unit P)
  commutes' z := by
    change (IsLocalization.lift (primeComplement_unit (L := L) P))
      (algebraMap ℂ (Localization.AtPrime P) z) = algebraMap ℂ L z
    rw [IsScalarTower.algebraMap_apply ℂ A (Localization.AtPrime P), IsLocalization.lift_eq,
      ← IsScalarTower.algebraMap_apply ℂ A L]

@[simp] theorem primeLocalizationToFraction_apply (P : Ideal A) [P.IsPrime] (a : A) :
    primeLocalizationToFraction (L := L) P (algebraMap A (Localization.AtPrime P) a) =
      algebraMap A L a :=
  IsLocalization.lift_eq (primeComplement_unit P) a

private theorem primeLocalizationToFraction_comp (P : Ideal A) [P.IsPrime] :
    CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A (Localization.AtPrime P)) ≫
      CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P) =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A L) := by
  ext x
  exact primeLocalizationToFraction_apply P x

/-- A genuine rational exterior form extends to the affine coordinate ring
if its restrictions come from the forms of all height-one localizations. -/
theorem exists_form_of_regular_at_heightOne
    {J : Type} [Fintype J] [LinearOrder J] (b : Module.Basis J A Ω[A⁄ℂ])
    (k : ℕ) (ω : Forms (CommAlgCat.of ℂ L) k)
    (hω : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 →
      ∃ ωP : Forms (CommAlgCat.of ℂ (Localization.AtPrime P)) k,
        formsMap (CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P)) k ωP = ω) :
    ∃ ωA : Forms (CommAlgCat.of ℂ A) k,
      formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A L)) k ωA = ω := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis b
  let : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let f := Localization.coefficientExteriorMap ℂ A L k
  have hf : IsBaseChange L f := Localization.coefficientExteriorMap_isBaseChange ℂ A L k
  have hden (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
      ∃ (ωA : Forms (CommAlgCat.of ℂ A) k) (a : A),
        a ∉ P ∧ algebraMap A L a • ω = f ωA := by
    let B := Localization.AtPrime P
    let fP := Localization.coefficientExteriorMap ℂ A B k
    let gP := formsMap (CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P)) k
    let : IsLocalizedModule P.primeCompl fP :=
      Localization.coefficientExteriorMap_isLocalizedModule ℂ A B P.primeCompl k
    obtain ⟨ωP,hP0⟩ := hω P hP
    obtain ⟨⟨ωA,a⟩,ha⟩ := IsLocalizedModule.surj P.primeCompl fP ωP
    refine ⟨ωA,a,a.2,?_⟩
    change (a : A) • ωP = fP ωA at ha
    have hag := congrArg gP ha
    have hsemilin :
        gP ((a : A) • ωP) = (algebraMap A L (a : A)) • ω := by
      rw [← IsScalarTower.algebraMap_smul B]
      exact (formsMap_smul (CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P)) k
        (algebraMap A B (a : A)) ωP).trans
        (by
          change primeLocalizationToFraction (L := L) P (algebraMap A B (a : A)) • gP ωP =
            algebraMap A L (a : A) • ω
          rw [primeLocalizationToFraction_apply]
          exact congrArg (algebraMap A L (a : A) • ·) hP0)
    have hcomp : gP (fP ωA) = f ωA := by
      let fA := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A B)
      let fB := CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P)
      let fL := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A L)
      have hfP : fP ωA = formsMap fA k ωA :=
        LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict A B k) ωA
      have hfL : f ωA = formsMap fL k ωA :=
        LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict A L k) ωA
      have hABC : fA ≫ fB = fL := primeLocalizationToFraction_comp P
      change formsMap fB k (fP ωA) = f ωA
      rw [hfP, ← formsMap_comp, hABC, ← hfL]
    exact hsemilin.symm.trans (hag.trans hcomp)
  obtain ⟨ωA,hA⟩ := exists_preimage_of_regular_at_heightOne f hf (b.exteriorPower k) ω hden
  exact ⟨ωA,(LinearMap.congr_fun
    (LocalizationNaturality.coefficientExteriorMap_restrict A L k) ωA).symm.trans hA⟩

#print axioms exists_form_of_regular_at_heightOne

end Forms

end
end MumfordUpstream.LocalizedFormNoPoles
