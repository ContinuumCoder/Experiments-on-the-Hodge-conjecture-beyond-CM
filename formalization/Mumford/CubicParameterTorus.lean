import Mumford.CubicFacetLaurentCoordinates

/-! The signed character ring of the three parameter coordinates is the
usual localization of the polynomial ring at the product of the coordinates. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CoordinateTorus (ι : Type*) := AddMonoidAlgebra ℂ (ι → ℤ)

private def signedPowers : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := rfl
  map_add' _ _ := funext fun _ => Int.natCast_add _ _

def polynomialToCoordinateTorus : MvPolynomial ι ℂ →+* CoordinateTorus ι :=
  AddMonoidAlgebra.mapDomainRingHom ℂ signedPowers

@[simp] theorem polynomialToCoordinateTorus_X (i : ι) :
    polynomialToCoordinateTorus (X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  by_cases h : i = j
  · subst j
    simp [signedPowers]
  · simp [signedPowers, Finsupp.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h)]

@[simp] theorem polynomialToCoordinateTorus_C (a : ℂ) :
    polynomialToCoordinateTorus (ι := ι) (C a) = AddMonoidAlgebra.single 0 a := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 a) = _
  simp

private theorem signedPowers_injective : Function.Injective (signedPowers (ι := ι)) := by
  intro a b h
  ext j
  exact Int.ofNat_inj.mp (congrFun h j)

def coordinateTorusDenominator : MvPolynomial ι ℂ := ∏ i : ι, X i

private def allPowers : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

private theorem coordinateTorusDenominator_eq_monomial :
    coordinateTorusDenominator (ι := ι) = monomial allPowers 1 := by
  have e : (∑ j : ι, Finsupp.single j (1 : ℕ)) = allPowers := by
    ext i
    simp [allPowers, Finset.sum_apply, Finsupp.single_apply]
  rw [← e]
  change (∏ j : ι, AddMonoidAlgebra.single (Finsupp.single j 1) (1 : ℂ)) =
    AddMonoidAlgebra.single (∑ j : ι, Finsupp.single j 1) 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem clearSignedPowers (e : ι → ℤ) :
    ∃ (n : ℕ) (f : ι →₀ ℕ), e + n • signedPowers allPowers = signedPowers f := by
  let n := ∑ j, (-e j).toNat
  let f : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (e j + n).toNat)
  refine ⟨n, f, ?_⟩
  funext j
  have hj : (-e j).toNat ≤ n := Finset.single_le_sum
    (f := fun i => (-e i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h : 0 ≤ e j + (n : ℤ) := by omega
  simp [signedPowers, allPowers, f, h, Int.ofNat_toNat]

private theorem characterPower (e : ι → ℤ) (n : ℕ) :
    (AddMonoidAlgebra.single e (1 : ℂ)) ^ n = AddMonoidAlgebra.single (n • e) 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]

local instance : Algebra (MvPolynomial ι ℂ) (CoordinateTorus ι) := polynomialToCoordinateTorus.toAlgebra

/-- Inverting all independent coordinates introduces exactly the integer
exponents of the coordinate torus. -/
theorem coordinateTorus_isLocalization :
    IsLocalization.Away (coordinateTorusDenominator (ι := ι)) (CoordinateTorus ι) := by
  let p : MvPolynomial ι ℂ := coordinateTorusDenominator
  let x := polynomialToCoordinateTorus p
  have hx : x = AddMonoidAlgebra.single (signedPowers allPowers) 1 := by
    change polynomialToCoordinateTorus (coordinateTorusDenominator (ι := ι)) = _
    rw [coordinateTorusDenominator_eq_monomial]
    exact AddMonoidAlgebra.mapDomain_single
  apply IsLocalization.Away.mk
  · change IsUnit x
    refine ⟨Units.mkOfMulEqOne x (AddMonoidAlgebra.single (-signedPowers allPowers) 1) ?_, rfl⟩
    rw [hx, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  · intro s
    change ∃ n c, s * x ^ n = polynomialToCoordinateTorus c
    induction s using AddMonoidAlgebra.induction_on with
    | of e =>
      obtain ⟨n,f,hf⟩ := clearSignedPowers e
      refine ⟨n, monomial f 1, ?_⟩
      change AddMonoidAlgebra.single e 1 * x ^ n = _
      rw [hx, characterPower, AddMonoidAlgebra.single_mul_single, mul_one, hf]
      exact AddMonoidAlgebra.mapDomain_single.symm
    | add s t hs ht =>
      obtain ⟨n,y,hy⟩ := hs
      obtain ⟨m,z,hz⟩ := ht
      refine ⟨n + m, y * p ^ m + z * p ^ n, ?_⟩
      calc
        _ = (s * x ^ n) * x ^ m + (t * x ^ m) * x ^ n := by rw [pow_add]; ring
        _ = _ := by rw [hy, hz, map_add, map_mul, map_mul, map_pow, map_pow]
    | smul r s hs =>
      obtain ⟨n,y,hy⟩ := hs
      refine ⟨n, r • y, ?_⟩
      rw [smul_mul_assoc, hy]
      exact ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ signedPowers).toLinearMap.map_smul r y).symm
  · intro b c h
    obtain rfl := AddMonoidAlgebra.mapDomain_injective (f := signedPowers) signedPowers_injective h
    exact ⟨0,rfl⟩

end

abbrev ParameterPolynomial := MvPolynomial (Fin 3) ℂ
abbrev ParameterTorus := CoordinateTorus (Fin 3)
abbrev parameterPolynomialToTorus := polynomialToCoordinateTorus (ι := Fin 3)
abbrev parameterTorusDenominator := coordinateTorusDenominator (ι := Fin 3)

@[simp] theorem parameterPolynomialToTorus_X (i : Fin 3) :
    parameterPolynomialToTorus (X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 :=
  polynomialToCoordinateTorus_X i

@[simp] theorem parameterPolynomialToTorus_C (a : ℂ) :
    parameterPolynomialToTorus (C a) = AddMonoidAlgebra.single 0 a :=
  polynomialToCoordinateTorus_C a

local instance : Algebra ParameterPolynomial ParameterTorus := parameterPolynomialToTorus.toAlgebra

theorem parameterTorus_isLocalization : IsLocalization.Away parameterTorusDenominator ParameterTorus :=
  coordinateTorus_isLocalization

#print axioms coordinateTorus_isLocalization
#print axioms parameterTorus_isLocalization

end
end Mumford.Cubic.Toric
