import Mumford.CubicLogMonomialRegularity
import Mumford.CubicToricChartPolynomial
import Mumford.CubicToricIdealLaurent

/-! The character algebra of the Newton torus is the same localization
as the one used for native logarithmic Kähler forms. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix

noncomputable section
set_option maxHeartbeats 4500000

private abbrev P := MvPolynomial (Fin 5) ℂ

private abbrev torusEquation : P :=
  etalePolynomialBoundaryProduct (K := ℂ) (A := P) (Finset.univ : Finset (Fin 5))

private def emptyFaceCharacter (a : Fin 29) : faceMonoid a ∅ ≃+ LatticeCharacter where
  toFun u := u.val
  invFun u := ⟨u,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def emptyFaceLaurent (a : Fin 29) : FaceRing a ∅ ≃+* LaurentRing :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (emptyFaceCharacter a)

private theorem chartPolynomialEquiv_torusEquation (a : Fin 29) :
    chartPolynomialEquiv a (chartFaceMonomial a ∅) = torusEquation := by
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
      (AddMonoidAlgebra.single (genericFaceEquation a ∅ Finset.univ) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change (monomial _ (1 : ℂ)) = ∏ i, (X i : P)
  rw [show (∏ i, (X i : P)) = ∏ i, (X i : P) ^ (1 : Fin 5 → ℕ) i by simp, MvPolynomial.prod_X_pow]
  apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : ℂ))
  ext i
  change (chartCharacterPowers a (localizationCharacter a ∅) i).toNat =
    Finsupp.indicator Finset.univ (fun (_ : Fin 5) _ => 1) i
  rw [chartCharacterPowers_localization]
  simp

local instance chartToEmptyFaceAlgebra (a : Fin 29) : Algebra (ChartRing a) (FaceRing a ∅) :=
  (chartToFace a ∅).toAlgebra

local instance emptyFace_isLocalization (a : Fin 29) :
    IsLocalization.Away (chartFaceMonomial a ∅) (FaceRing a ∅) :=
  faceRing_isLocalization a ∅

private theorem torusPowers_map (a : Fin 29) :
    (Submonoid.powers (chartFaceMonomial a ∅)).map (chartPolynomialEquiv a).toMonoidHom =
      Submonoid.powers torusEquation := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (chartPolynomialEquiv_torusEquation a)

def nativeLaurentTorusEquiv (a : Fin 29) : LaurentRing ≃+* NewtonChartTorus a :=
  (emptyFaceLaurent a).symm.trans
    (IsLocalization.ringEquivOfRingEquiv (FaceRing a ∅) (NewtonChartTorus a)
      (chartPolynomialEquiv a) (torusPowers_map a))

theorem nativeLaurentTorusEquiv_chart (a : Fin 29) (x : ChartRing a) :
    nativeLaurentTorusEquiv a (emptyFaceLaurent a (chartToFace a ∅ x)) =
      algebraMap P (NewtonChartTorus a) (chartPolynomialEquiv a x) := by
  rw [nativeLaurentTorusEquiv,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := FaceRing a ∅) (Q := NewtonChartTorus a)
    (torusPowers_map a) x

private def originalChartToLaurent (a : Fin 29) : ChartRing a →+* LaurentRing :=
  (emptyFaceLaurent a).toRingHom.comp (chartToFace a ∅)

private theorem originalChartToLaurent_eq (a : Fin 29) :
    originalChartToLaurent a = AddMonoidAlgebra.mapDomainRingHom ℂ
      { toFun := fun u : faceMonoid a Finset.univ => u.val
        map_zero' := rfl
        map_add' := fun _ _ => rfl } := by
  change (AddMonoidAlgebra.mapDomainRingHom ℂ (emptyFaceCharacter a).toAddMonoidHom).comp
    (AddMonoidAlgebra.mapDomainRingHom ℂ (faceMonoidIncl a ∅)) = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

theorem nativeLaurentTorusEquiv_chartInclusion (a : Fin 29) (x : ChartRing a) :
    nativeLaurentTorusEquiv a (AddMonoidAlgebra.mapDomain
      (fun u : faceMonoid a Finset.univ => u.val) x) =
        algebraMap P (NewtonChartTorus a) (chartPolynomialEquiv a x) := by
  have h := nativeLaurentTorusEquiv_chart a x
  change nativeLaurentTorusEquiv a (originalChartToLaurent a x) = _ at h
  rw [originalChartToLaurent_eq] at h
  exact h

theorem nativeLaurentTorusEquiv_mem_polynomial_iff (a : Fin 29) (g : LaurentRing) :
    nativeLaurentTorusEquiv a g ∈ Set.range (algebraMap P (NewtonChartTorus a)) ↔
      ∀ u ∈ g.coeff.support, ∀ i, 0 ≤ chartCharacterPowers a u i := by
  have he : nativeLaurentTorusEquiv a g ∈ Set.range (algebraMap P (NewtonChartTorus a)) ↔
      g ∈ Set.range (originalChartToLaurent a) := by
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨x,rfl⟩ := (chartPolynomialEquiv a).surjective p
      refine ⟨x,(nativeLaurentTorusEquiv a).injective ?_⟩
      exact (nativeLaurentTorusEquiv_chart a x).trans hp
    · rintro ⟨x,rfl⟩
      exact ⟨chartPolynomialEquiv a x,(nativeLaurentTorusEquiv_chart a x).symm⟩
  rw [he,originalChartToLaurent_eq]
  let f : faceMonoid a Finset.univ →+ LatticeCharacter :=
    { toFun := fun x => x.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change g ∈ Set.range (AddMonoidAlgebra.mapDomainRingHom ℂ f) ↔ _
  constructor
  · rintro ⟨h,rfl⟩ u hu
    change u ∈ (Finsupp.mapDomain Subtype.val h.coeff).support at hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    intro i
    exact v.property i (Finset.mem_univ i)
  · intro h
    have hh : (g.coeff.support : Set LatticeCharacter) ⊆ Set.range f := by
      intro u hu
      exact ⟨⟨u,fun i _ => h u hu i⟩,rfl⟩
    exact ⟨AddMonoidAlgebra.comapDomain f Subtype.val_injective g,
      AddMonoidAlgebra.mapDomain_comapDomain hh _⟩

private theorem nativeLaurentTorusEquiv_single_nonnegative (a : Fin 29) (u : LatticeCharacter)
    (h : ∀ i, 0 ≤ chartCharacterPowers a u i) (c : ℂ) :
    nativeLaurentTorusEquiv a (AddMonoidAlgebra.single u c) =
      algebraMap P (NewtonChartTorus a)
        (monomial (Finsupp.equivFunOnFinite.symm (fun i => (chartCharacterPowers a u i).toNat)) c) := by
  let x : ChartRing a := AddMonoidAlgebra.single ⟨u,fun i _ => h i⟩ c
  have hx : originalChartToLaurent a x = AddMonoidAlgebra.single u c := by
    rw [originalChartToLaurent_eq,AddMonoidAlgebra.mapDomainRingHom_apply]
    dsimp only [x]
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  rw [← hx]
  change nativeLaurentTorusEquiv a (emptyFaceLaurent a (chartToFace a ∅ x)) = _
  rw [nativeLaurentTorusEquiv_chart]
  congr 1
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a) x = _
  dsimp only [x]
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem nativeLaurentTorusEquiv_single_one_nonnegative (a : Fin 29) (u : LatticeCharacter)
    (h : ∀ i, 0 ≤ chartCharacterPowers a u i) :
    nativeLaurentTorusEquiv a (AddMonoidAlgebra.single u 1) =
      torusLaurentMonomial a (chartCharacterPowers a u) := by
  let e (i : Fin 5) := (chartCharacterPowers a u i).toNat
  have he : (fun i => (e i : ℤ)) = chartCharacterPowers a u :=
    funext fun i => Int.toNat_of_nonneg (h i)
  rw [nativeLaurentTorusEquiv_single_nonnegative a u h,← he,torusLaurentMonomial_natCast,prod_X_pow]
  congr 1
  apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : ℂ))
  ext i
  simp [e,max_eq_left (h i)]

theorem nativeLaurentTorusEquiv_single_zero (a : Fin 29) (c : ℂ) :
    nativeLaurentTorusEquiv a (AddMonoidAlgebra.single 0 c) = algebraMap ℂ (NewtonChartTorus a) c := by
  rw [nativeLaurentTorusEquiv_single_nonnegative a 0 (fun _ => by simp [chartCharacterPowers])]
  have hz : Finsupp.equivFunOnFinite.symm (fun i => (chartCharacterPowers a 0 i).toNat) = 0 := by
    ext i
    simp [chartCharacterPowers]
  rw [hz,monomial_zero']
  exact (IsScalarTower.algebraMap_apply ℂ P (NewtonChartTorus a) c).symm

theorem nativeLaurentTorusEquiv_single_one (a : Fin 29) (u : LatticeCharacter) :
    nativeLaurentTorusEquiv a (AddMonoidAlgebra.single u 1) =
      torusLaurentMonomial a (chartCharacterPowers a u) := by
  let e := chartCharacterPowers a u
  let v := chartCharacterOfPowers a (fun i => ((-e i).toNat : ℤ))
  have hv : chartCharacterPowers a v = fun i => ((-e i).toNat : ℤ) :=
    chartCharacterPowers_characterOfPowers a _
  have hAdd : chartCharacterPowers a (u+v) = chartCharacterPowers a u + chartCharacterPowers a v := by
    simp only [chartCharacterPowers,mulVec_add]
  have hV (i : Fin 5) : 0 ≤ chartCharacterPowers a v i := by
    rw [hv]
    exact Int.natCast_nonneg _
  have hUV (i : Fin 5) : 0 ≤ chartCharacterPowers a (u+v) i := by
    rw [hAdd,hv]
    change 0 ≤ e i + ((-e i).toNat : ℤ)
    omega
  have heq : nativeLaurentTorusEquiv a (AddMonoidAlgebra.single (u+v) 1) =
      nativeLaurentTorusEquiv a (AddMonoidAlgebra.single u 1) *
        nativeLaurentTorusEquiv a (AddMonoidAlgebra.single v 1) := by
    rw [← map_mul,AddMonoidAlgebra.single_mul_single,one_mul]
  rw [nativeLaurentTorusEquiv_single_one_nonnegative a (u+v) hUV,
    nativeLaurentTorusEquiv_single_one_nonnegative a v hV,hAdd,torusLaurentMonomial_add] at heq
  let w : (NewtonChartTorus a)ˣ := ∏ i, torusCoordinateUnit a i ^ chartCharacterPowers a v i
  change _ * (w : NewtonChartTorus a) = _ * (w : NewtonChartTorus a) at heq
  exact (w.isUnit.mul_right_cancel heq).symm

def nativeLaurentTorusAlgEquiv (a : Fin 29) : LaurentRing ≃ₐ[ℂ] NewtonChartTorus a where
  __ := nativeLaurentTorusEquiv a
  commutes' c := nativeLaurentTorusEquiv_single_zero a c

def nativeFaceToTorus (a : Fin 29) (S : NewtonFace) : NewtonFaceRing S →+* NewtonChartTorus a :=
  (nativeLaurentTorusEquiv a).toRingHom.comp (rayRingToLaurent S)

theorem nativeFaceToTorus_mem_range_iff (a : Fin 29) (S : NewtonFace) (g : LaurentRing) :
    nativeLaurentTorusEquiv a g ∈ Set.range (nativeFaceToTorus a S) ↔
      ∀ u ∈ g.coeff.support, ∀ p ∈ S.val, 0 ≤ characterPairing u p := by
  constructor
  · rintro ⟨h,hh⟩
    have hEq : rayRingToLaurent S h = g := (nativeLaurentTorusEquiv a).injective hh
    rw [← hEq]
    intro u hu p hp
    change u ∈ (Finsupp.mapDomain Subtype.val h.coeff).support at hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact v.property p hp
  · intro h
    have hh : (g.coeff.support : Set LatticeCharacter) ⊆ Set.range (canonicalCharacterInclusion S) := by
      intro u hu
      exact ⟨⟨u,h u hu⟩,rfl⟩
    obtain ⟨x,hx⟩ : g ∈ Set.range (rayRingToLaurent S) :=
      ⟨AddMonoidAlgebra.comapDomain (canonicalCharacterInclusion S) Subtype.val_injective g,
        AddMonoidAlgebra.mapDomain_comapDomain hh _⟩
    exact ⟨x,congrArg (nativeLaurentTorusEquiv a) hx⟩

#print axioms nativeLaurentTorusEquiv_mem_polynomial_iff
#print axioms nativeLaurentTorusEquiv_single_one
#print axioms nativeFaceToTorus_mem_range_iff

end
end Mumford.Cubic.Toric
