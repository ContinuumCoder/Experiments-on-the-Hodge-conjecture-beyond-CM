import Mumford.CubicNewton

/-!
# The coefficient ring of the two Newton-face calculations

The normalization and the inverse linear coordinate changes involve
the denominators 150, 35, and 25. The six quartics and their constant
terms are computed in the localization away from their product, so the
same formulas specialize to characteristic zero and to the two residue fields.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The variable retained in an axis restriction of the local quartic. -/
inductive NewtonAxis where
  | p
  | q
  | r

namespace NewtonAxis

def slice {R : Type*} [Semiring R] (a : NewtonAxis) (s : R) : NewtonCoordinates R :=
  match a with
  | p => ⟨s, 0, 0, 1⟩
  | q => ⟨0, s, 0, 1⟩
  | r => ⟨0, 0, s, 1⟩

end NewtonAxis

def edgeMod19 : NewtonAxis → (ZMod 19)[X]
  | .p => phi0p
  | .q => phi0q
  | .r => phi0r

def edgeMod13 : NewtonAxis → (ZMod 13)[X]
  | .p => phi1p
  | .q => phi1q
  | .r => phi1r

section ChangeOfCoefficients

variable {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)

def mapDirection (d : Direction R) : Direction S :=
  ⟨i d.h, i d.b, i d.f, i d.x⟩

def mapNewtonCoordinates (c : NewtonCoordinates R) : NewtonCoordinates S :=
  ⟨i c.p, i c.q, i c.r, i c.t⟩

@[simp] theorem mapNewtonCoordinates_slice (a : NewtonAxis) (s : R) :
    mapNewtonCoordinates i (a.slice s) = a.slice (i s) := by
  cases a <;> simp [mapNewtonCoordinates, NewtonAxis.slice]

@[simp] theorem mapDirection_inverseNumerator0 (c : NewtonCoordinates R) :
    mapDirection i (inverseNumerator0 c) = inverseNumerator0 (mapNewtonCoordinates i c) := by
  apply Direction.ext <;> simp [mapDirection, inverseNumerator0, mapNewtonCoordinates, map_ofNat]

@[simp] theorem mapDirection_inverseNumerator1 (c : NewtonCoordinates R) :
    mapDirection i (inverseNumerator1 c) = inverseNumerator1 (mapNewtonCoordinates i c) := by
  apply Direction.ext <;> simp [mapDirection, inverseNumerator1, mapNewtonCoordinates, map_ofNat]

@[simp] theorem mapDirection_scaleDirection (a : R) (d : Direction R) :
    mapDirection i (scaleDirection a d) = scaleDirection (i a) (mapDirection i d) := by
  apply Direction.ext <;> simp [mapDirection, scaleDirection]

@[simp] theorem map_scaledQuartic0 (d : Direction R) :
    i (scaledQuartic0 d) = scaledQuartic0 (mapDirection i d) := by
  simp [scaledQuartic0, localForms0, mapDirection, map_ofNat]

@[simp] theorem map_scaledQuartic1 (d : Direction R) :
    i (scaledQuartic1 d) = scaledQuartic1 (mapDirection i d) := by
  simp [scaledQuartic1, localForms1, mapDirection, map_ofNat]

/-- The quartic at `o₀` in Newton coordinates. The scalars stand for `1/150` and `1/35`. -/
def newtonQuartic0 (a b : R) (c : NewtonCoordinates R) : R :=
  a * scaledQuartic0 (scaleDirection b (inverseNumerator0 c))

/-- The quartic at `o₁` in Newton coordinates. The scalars stand for `1/150` and `1/25`. -/
def newtonQuartic1 (a b : R) (c : NewtonCoordinates R) : R :=
  a * scaledQuartic1 (scaleDirection b (inverseNumerator1 c))

@[simp] theorem map_newtonQuartic0 (a b : R) (c : NewtonCoordinates R) :
    i (newtonQuartic0 a b c) = newtonQuartic0 (i a) (i b) (mapNewtonCoordinates i c) := by
  simp [newtonQuartic0]

@[simp] theorem map_newtonQuartic1 (a b : R) (c : NewtonCoordinates R) :
    i (newtonQuartic1 a b c) = newtonQuartic1 (i a) (i b) (mapNewtonCoordinates i c) := by
  simp [newtonQuartic1]

end ChangeOfCoefficients

/-- Common coefficient ring for both quartics. -/
abbrev NewtonCoefficientRing := Localization.Away (131250 : ℤ)

namespace NewtonCoefficientRing

private def invDenominator : NewtonCoefficientRing :=
  IsLocalization.Away.invSelf (131250 : ℤ)

def inv150 : NewtonCoefficientRing := 875 * invDenominator
def inv35 : NewtonCoefficientRing := 3750 * invDenominator
def inv25 : NewtonCoefficientRing := 5250 * invDenominator

theorem mul_inv150 : (150 : NewtonCoefficientRing) * inv150 = 1 := by
  rw [inv150, ← mul_assoc, show (150 : NewtonCoefficientRing) * 875 =
    algebraMap ℤ NewtonCoefficientRing (131250 : ℤ) by norm_num]
  exact IsLocalization.Away.mul_invSelf _

theorem mul_inv35 : (35 : NewtonCoefficientRing) * inv35 = 1 := by
  rw [inv35, ← mul_assoc, show (35 : NewtonCoefficientRing) * 3750 =
    algebraMap ℤ NewtonCoefficientRing (131250 : ℤ) by norm_num]
  exact IsLocalization.Away.mul_invSelf _

theorem mul_inv25 : (25 : NewtonCoefficientRing) * inv25 = 1 := by
  rw [inv25, ← mul_assoc, show (25 : NewtonCoefficientRing) * 5250 =
    algebraMap ℤ NewtonCoefficientRing (131250 : ℤ) by norm_num]
  exact IsLocalization.Away.mul_invSelf _

def toField (K : Type*) [Field K] (h : (131250 : K) ≠ 0) : NewtonCoefficientRing →+* K :=
  IsLocalization.Away.lift (g := Int.castRingHom K) (131250 : ℤ)
    (isUnit_iff_ne_zero.mpr (by simpa using h))

theorem toField_injective (K : Type*) [Field K] [CharZero K] (h : (131250 : K) ≠ 0) :
    Function.Injective (toField K h) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (131250 : ℤ))]
  intro a b
  refine ⟨congrArg (toField K h), fun he => ?_⟩
  have hc : (a : K) = (b : K) := by simpa [toField] using he
  exact congrArg (algebraMap ℤ NewtonCoefficientRing) (Int.cast_injective hc)

def toCharZero (K : Type*) [Field K] [CharZero K] : NewtonCoefficientRing →+* K :=
  toField K (by norm_num)

theorem toCharZero_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (toCharZero K) :=
  toField_injective K _

def reduce19 : NewtonCoefficientRing →+* ZMod 19 := toField (ZMod 19) (by decide)
def reduce13 : NewtonCoefficientRing →+* ZMod 13 := toField (ZMod 13) (by decide)

section ImageOfInverses

variable {K : Type*} [Field K]

theorem map_inv150 (i : NewtonCoefficientRing →+* K) {a : K} (h : (150 : K) * a = 1) :
    i inv150 = a := by
  have hi : (150 : K) * i inv150 = 1 := by simpa [map_ofNat] using congrArg i mul_inv150
  have hn : (150 : K) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ hn (hi.trans h.symm)

theorem map_inv35 (i : NewtonCoefficientRing →+* K) {a : K} (h : (35 : K) * a = 1) :
    i inv35 = a := by
  have hi : (35 : K) * i inv35 = 1 := by simpa [map_ofNat] using congrArg i mul_inv35
  have hn : (35 : K) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ hn (hi.trans h.symm)

theorem map_inv25 (i : NewtonCoefficientRing →+* K) {a : K} (h : (25 : K) * a = 1) :
    i inv25 = a := by
  have hi : (25 : K) * i inv25 = 1 := by simpa [map_ofNat] using congrArg i mul_inv25
  have hn : (25 : K) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ hn (hi.trans h.symm)

@[simp] theorem reduce19_inv150 : reduce19 inv150 = 9 :=
  map_inv150 reduce19 (a := 9) (by decide)
@[simp] theorem reduce19_inv35 : reduce19 inv35 = 6 :=
  map_inv35 reduce19 (a := 6) (by decide)
@[simp] theorem reduce13_inv150 : reduce13 inv150 = 2 :=
  map_inv150 reduce13 (a := 2) (by decide)
@[simp] theorem reduce13_inv25 : reduce13 inv25 = 12 :=
  map_inv25 reduce13 (a := 12) (by decide)

variable [CharZero K]

@[simp] theorem toCharZero_inv150 : toCharZero K inv150 = (150 : K)⁻¹ :=
  map_inv150 _ (mul_inv_cancel₀ (by norm_num))

@[simp] theorem toCharZero_inv35 : toCharZero K inv35 = (35 : K)⁻¹ :=
  map_inv35 _ (mul_inv_cancel₀ (by norm_num))

@[simp] theorem toCharZero_inv25 : toCharZero K inv25 = (25 : K)⁻¹ :=
  map_inv25 _ (mul_inv_cancel₀ (by norm_num))

end ImageOfInverses

end NewtonCoefficientRing

open NewtonCoefficientRing

def localizedDelta0 : NewtonCoefficientRing :=
  newtonQuartic0 inv150 inv35 ⟨0, 0, 0, 1⟩

def localizedDelta1 : NewtonCoefficientRing :=
  newtonQuartic1 inv150 inv25 ⟨0, 0, 0, 1⟩

def localizedEdge0 (a : NewtonAxis) : NewtonCoefficientRing[X] :=
  newtonQuartic0 (C inv150) (C inv35) (a.slice X) - C localizedDelta0

def localizedEdge1 (a : NewtonAxis) : NewtonCoefficientRing[X] :=
  newtonQuartic1 (C inv150) (C inv25) (a.slice X) - C localizedDelta1

/-- The constant of the quartic at `o₀` in characteristic zero. -/
def delta0 (K : Type*) [Field K] : K :=
  newtonQuartic0 (150 : K)⁻¹ (35 : K)⁻¹ ⟨0, 0, 0, 1⟩

/-- The constant of the quartic at `o₁` in characteristic zero. -/
def delta1 (K : Type*) [Field K] : K :=
  newtonQuartic1 (150 : K)⁻¹ (25 : K)⁻¹ ⟨0, 0, 0, 1⟩

def edge0 (K : Type*) [Field K] (a : NewtonAxis) : K[X] :=
  newtonQuartic0 (C (150 : K)⁻¹) (C (35 : K)⁻¹) (a.slice X) - C (delta0 K)

def edge1 (K : Type*) [Field K] (a : NewtonAxis) : K[X] :=
  newtonQuartic1 (C (150 : K)⁻¹) (C (25 : K)⁻¹) (a.slice X) - C (delta1 K)

private theorem specializeQuartic0 {K : Type*} [Field K]
    (i : NewtonCoefficientRing →+* K) (a : NewtonAxis) :
    (newtonQuartic0 (C inv150) (C inv35) (a.slice X)).map i =
      newtonQuartic0 (C (i inv150)) (C (i inv35)) (a.slice X) := by
  simpa only [mapNewtonCoordinates_slice, coe_mapRingHom, Polynomial.map_C, map_X]
    using map_newtonQuartic0 (mapRingHom i) (C inv150) (C inv35) (a.slice X)

private theorem specializeQuartic1 {K : Type*} [Field K]
    (i : NewtonCoefficientRing →+* K) (a : NewtonAxis) :
    (newtonQuartic1 (C inv150) (C inv25) (a.slice X)).map i =
      newtonQuartic1 (C (i inv150)) (C (i inv25)) (a.slice X) := by
  simpa only [mapNewtonCoordinates_slice, coe_mapRingHom, Polynomial.map_C, map_X]
    using map_newtonQuartic1 (mapRingHom i) (C inv150) (C inv25) (a.slice X)

@[simp] theorem localizedDelta0_toCharZero (K : Type*) [Field K] [CharZero K] :
    toCharZero K localizedDelta0 = delta0 K := by
  simp [localizedDelta0, delta0, mapNewtonCoordinates]

@[simp] theorem localizedDelta1_toCharZero (K : Type*) [Field K] [CharZero K] :
    toCharZero K localizedDelta1 = delta1 K := by
  simp [localizedDelta1, delta1, mapNewtonCoordinates]

@[simp] theorem localizedEdge0_toCharZero (K : Type*) [Field K] [CharZero K] (a : NewtonAxis) :
    (localizedEdge0 a).map (toCharZero K) = edge0 K a := by
  rw [localizedEdge0, edge0, Polynomial.map_sub, Polynomial.map_C, localizedDelta0_toCharZero,
    specializeQuartic0, toCharZero_inv150, toCharZero_inv35]

@[simp] theorem localizedEdge1_toCharZero (K : Type*) [Field K] [CharZero K] (a : NewtonAxis) :
    (localizedEdge1 a).map (toCharZero K) = edge1 K a := by
  rw [localizedEdge1, edge1, Polynomial.map_sub, Polynomial.map_C, localizedDelta1_toCharZero,
    specializeQuartic1, toCharZero_inv150, toCharZero_inv25]

@[simp] theorem localizedDelta0_reduce19 : reduce19 localizedDelta0 = 17 := by
  have hp : newtonQuartic0 9 6 (⟨0, 0, 0, 1⟩ : NewtonCoordinates ((ZMod 19)[X])) = 17 := by
    rw [newtonQuartic0, inverseMod19_eq]
    exact reducedQuartic0_delta
  have h := congrArg (evalRingHom (0 : ZMod 19)) hp
  rw [map_newtonQuartic0 (evalRingHom (0 : ZMod 19))] at h
  simpa [localizedDelta0, mapNewtonCoordinates, map_ofNat] using h

@[simp] theorem localizedDelta1_reduce13 : reduce13 localizedDelta1 = 6 := by
  have hp : newtonQuartic1 2 12 (⟨0, 0, 0, 1⟩ : NewtonCoordinates ((ZMod 13)[X])) = 6 := by
    rw [newtonQuartic1, inverseMod13_eq]
    exact reducedQuartic1_delta
  have h := congrArg (evalRingHom (0 : ZMod 13)) hp
  rw [map_newtonQuartic1 (evalRingHom (0 : ZMod 13))] at h
  simpa [localizedDelta1, mapNewtonCoordinates, map_ofNat] using h

@[simp] theorem localizedEdge0_reduce19 (a : NewtonAxis) :
    (localizedEdge0 a).map reduce19 = edgeMod19 a := by
  rw [localizedEdge0, Polynomial.map_sub, Polynomial.map_C, localizedDelta0_reduce19,
    specializeQuartic0, reduce19_inv150, reduce19_inv35]
  simp only [C_ofNat]
  rw [newtonQuartic0, inverseMod19_eq]
  change reducedQuartic0 (a.slice X) - 17 = edgeMod19 a
  cases a
  · rw [NewtonAxis.slice, reducedQuartic0_p, edgeMod19]; ring
  · rw [NewtonAxis.slice, reducedQuartic0_q, edgeMod19]; ring
  · rw [NewtonAxis.slice, reducedQuartic0_r, edgeMod19]; ring

@[simp] theorem localizedEdge1_reduce13 (a : NewtonAxis) :
    (localizedEdge1 a).map reduce13 = edgeMod13 a := by
  rw [localizedEdge1, Polynomial.map_sub, Polynomial.map_C, localizedDelta1_reduce13,
    specializeQuartic1, reduce13_inv150, reduce13_inv25]
  simp only [C_ofNat]
  rw [newtonQuartic1, inverseMod13_eq]
  change reducedQuartic1 (a.slice X) - 6 = edgeMod13 a
  cases a
  · rw [NewtonAxis.slice, reducedQuartic1_p, edgeMod13]; ring
  · rw [NewtonAxis.slice, reducedQuartic1_q, edgeMod13]; ring
  · rw [NewtonAxis.slice, reducedQuartic1_r, edgeMod13]; ring

theorem edgeMod19_natDegree (a : NewtonAxis) : (edgeMod19 a).natDegree = 4 := by
  cases a <;> simp only [edgeMod19, phi0p, phi0q, phi0r] <;> compute_degree!

theorem edgeMod13_natDegree (a : NewtonAxis) : (edgeMod13 a).natDegree = 4 := by
  cases a <;> simp only [edgeMod13, phi1p, phi1q, phi1r] <;> compute_degree!

theorem localizedEdge0_natDegree (a : NewtonAxis) : (localizedEdge0 a).natDegree = 4 := by
  refine le_antisymm ?_ (edgeMod19_natDegree a ▸ (localizedEdge0_reduce19 a ▸
    (natDegree_map_le (f := reduce19) (p := localizedEdge0 a))))
  cases a <;> dsimp [localizedEdge0, newtonQuartic0, scaledQuartic0, NewtonAxis.slice,
    scaleDirection, inverseNumerator0, localForms0] <;> compute_degree!

theorem localizedEdge1_natDegree (a : NewtonAxis) : (localizedEdge1 a).natDegree = 4 := by
  refine le_antisymm ?_ (edgeMod13_natDegree a ▸ (localizedEdge1_reduce13 a ▸
    (natDegree_map_le (f := reduce13) (p := localizedEdge1 a))))
  cases a <;> dsimp [localizedEdge1, newtonQuartic1, scaledQuartic1, NewtonAxis.slice,
    scaleDirection, inverseNumerator1, localForms1] <;> compute_degree!

theorem edge0_natDegree (K : Type*) [Field K] [CharZero K] (a : NewtonAxis) :
    (edge0 K a).natDegree = 4 := by
  rw [← localizedEdge0_toCharZero, natDegree_map_eq_of_injective (toCharZero_injective K),
    localizedEdge0_natDegree]

theorem edge1_natDegree (K : Type*) [Field K] [CharZero K] (a : NewtonAxis) :
    (edge1 K a).natDegree = 4 := by
  rw [← localizedEdge1_toCharZero, natDegree_map_eq_of_injective (toCharZero_injective K),
    localizedEdge1_natDegree]

end

end Mumford.Cubic
