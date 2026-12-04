import Mumford.CubicToricZeroPoleH2
import Mumford.CubicToricZeroPoleFrame

/-! The exterior differential in the oriented torus frame preserves the
coefficient modules of logarithmic forms along the exceptional boundary. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

def exteriorCoefficient (k : Fin 5) (u : LatticeCharacter) : ℂ :=
  (-1 : ℂ) ^ k.val * (u k : ℂ)

/-- In the oriented frame, differentiation of the coefficient of the
four-wedge omitting `k` multiplies a monomial by its `k`-th exponent,
with the sign from restoring the order of the five differentials. -/
def differentiateCoefficient (k : Fin 5) : (LatticeCharacter →₀ ℂ) →+ (LatticeCharacter →₀ ℂ) where
  toFun g := Finsupp.onFinset g.support (fun u => exteriorCoefficient k u * g u)
    (fun u hu => Finsupp.mem_support_iff.mpr (fun he => hu (by rw [he, mul_zero])))
  map_zero' := by
    ext u
    simp
  map_add' g h := by
    ext u
    simp [mul_add]

theorem differentiateCoefficient_apply (k : Fin 5) (g : LatticeCharacter →₀ ℂ) (u : LatticeCharacter) :
    differentiateCoefficient k g u = exteriorCoefficient k u * g u :=
  rfl

private theorem coordinatePairing (u : LatticeCharacter) (k : Fin 5) :
    characterPairing u ⟨k.val, by omega⟩ = u k := by
  unfold characterPairing
  have hr (i : Fin 5) : ray (⟨k.val, by omega⟩ : Fin 11) i = if k.val = i.val then 1 else 0 :=
    coordinate_ray _ k.isLt i
  simp only [hr, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [show k.val ≠ i.val from fun he => hi (Fin.ext he.symm)]
  · simp

theorem differentiateCoefficient_preserves_support (S : NewtonFace) (k : Fin 5)
    (g : LatticeCharacter →₀ ℂ) (hg : RayHeight.coefficientSupportsFace (zeroPoleHeight (fourHeightIndex k)) S g) :
    RayHeight.coefficientSupportsFace (zeroPoleHeight 5) S (differentiateCoefficient k g) := by
  intro u hu p hp
  have hprod : exteriorCoefficient k u * g u ≠ 0 := by
    rw [← differentiateCoefficient_apply]
    exact Finsupp.mem_support_iff.mp hu
  have hnonzero : g u ≠ 0 := fun he => hprod (by rw [he, mul_zero])
  have hExp : u k ≠ 0 := fun he => hprod (by simp [exteriorCoefficient, he])
  have hb := hg u (Finsupp.mem_support_iff.mpr hnonzero) p hp
  rw [zeroPoleHeight_cast] at hb ⊢
  by_cases hpk : p.val = k.val
  · have hpEq : p = ⟨k.val, by omega⟩ := Fin.ext hpk
    rw [hpEq] at hb ⊢
    rw [coordinatePairing] at hb ⊢
    have hbound : 0 ≤ u k := by simpa [zeroPoleThreshold, fourHeightIndex] using hb
    have hk : (k.val : ℕ) < 5 := k.isLt
    have ht : zeroPoleThreshold (5 : Fin 6) ⟨k.val, by omega⟩ = 1 := by
      simp [zeroPoleThreshold, hk, show k.val ≠ 5 by omega]
    rw [ht]
    omega
  · by_cases hpOld : p.val < 5
    · have hp5 : p.val ≠ 5 := by omega
      simpa [zeroPoleThreshold, hpOld, hpk, hp5, fourHeightIndex] using hb
    · simpa [zeroPoleThreshold, hpOld] using hb

private theorem exists_differentiateCoefficientSection (k : Fin 5) (S : NewtonFace)
    (x : Γ(zeroPoleCoefficient (fourHeightIndex k), openFace S)) :
    ∃ y : Γ(zeroPoleCoefficient 5, openFace S),
      RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) S y =
        differentiateCoefficient k
          (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight (fourHeightIndex k)) S x) :=
  RayHeight.exists_toricCoefficientSectionExpansion _ _ _
    (differentiateCoefficient_preserves_support S k _
      (RayHeight.toricCoefficientSectionExpansion_support _ _ x))

/-- The derivative on the actual ideal sections over a Newton face. -/
def differentiateCoefficientSection (k : Fin 5) (S : NewtonFace) :
    Γ(zeroPoleCoefficient (fourHeightIndex k), openFace S) →+
      Γ(zeroPoleCoefficient 5, openFace S) where
  toFun x := (exists_differentiateCoefficientSection k S x).choose
  map_zero' := (RayHeight.toricCoefficientSectionExpansion_injective _ S) (by
    rw [(exists_differentiateCoefficientSection k S _).choose_spec, map_zero, map_zero, map_zero])
  map_add' x y := (RayHeight.toricCoefficientSectionExpansion_injective _ S) (by
    rw [(exists_differentiateCoefficientSection k S (x + y)).choose_spec,
      (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) S).map_add,
      (exists_differentiateCoefficientSection k S x).choose_spec,
      (exists_differentiateCoefficientSection k S y).choose_spec, map_add, map_add])

theorem differentiateCoefficientSection_expansion (k : Fin 5) (S : NewtonFace)
    (x : Γ(zeroPoleCoefficient (fourHeightIndex k), openFace S)) :
    RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) S
      (differentiateCoefficientSection k S x) =
      differentiateCoefficient k
        (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight (fourHeightIndex k)) S x) :=
  (exists_differentiateCoefficientSection k S x).choose_spec

theorem differentiateCoefficientSection_restrict (k : Fin 5) {S T : NewtonFace} (h : S ≤ T)
    (x : Γ(zeroPoleCoefficient (fourHeightIndex k), openFace T)) :
    (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op
      (differentiateCoefficientSection k T x) =
      differentiateCoefficientSection k S
        ((zeroPoleCoefficient (fourHeightIndex k)).presheaf.map (homOfLE (openFace_le h)).op x) := by
  apply RayHeight.toricCoefficientSectionExpansion_injective _ S
  rw [RayHeight.toricCoefficientSectionExpansion_restrict _ h, differentiateCoefficientSection_expansion,
    differentiateCoefficientSection_expansion, RayHeight.toricCoefficientSectionExpansion_restrict _ h]

#print axioms differentiateCoefficientSection_restrict

end
end Mumford.Cubic.Toric
