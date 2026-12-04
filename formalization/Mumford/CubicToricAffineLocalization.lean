import Mumford.CubicToricCharacterOverlap
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Localization.Away.Basic

/-! The affine monoid algebras at the chart faces are actual
localizations of the monoid algebras of the maximal charts. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 5500000

def faceMonoid (a : Fin 29) (S : Finset (Fin 5)) : AddSubmonoid LatticeCharacter where
  carrier := {u | ∀ i ∈ S, 0 ≤ chartCharacterPowers a u i}
  zero_mem' i _ := by simp [chartCharacterPowers]
  add_mem' {u v} hu hv i hi := by
    rw [chartCharacterPowers,mulVec_add,Pi.add_apply]
    exact add_nonneg (hu i hi) (hv i hi)

abbrev ChartRing (a : Fin 29) := AddMonoidAlgebra ℂ (faceMonoid a Finset.univ)

abbrev FaceRing (a : Fin 29) (S : Finset (Fin 5)) := AddMonoidAlgebra ℂ (faceMonoid a S)

def faceMonoidMap (a : Fin 29) {S T : Finset (Fin 5)} (h : S ⊆ T) :
    faceMonoid a T →+ faceMonoid a S where
  toFun u := ⟨u.val,fun i hi => u.property i (h hi)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev faceMonoidIncl (a : Fin 29) (S : Finset (Fin 5)) :
    faceMonoid a Finset.univ →+ faceMonoid a S := faceMonoidMap a (Finset.subset_univ S)

def genericFaceEquation (a : Fin 29) (S T : Finset (Fin 5)) : faceMonoid a T :=
  ⟨localizationCharacter a S,fun i _ => by
    change 0 ≤ chartCharacterPowers a (localizationCharacter a S) i
    rw [chartCharacterPowers_localization]
    by_cases h : i ∈ S <;> simp [h]⟩

def faceMonomial (a : Fin 29) (S T : Finset (Fin 5)) : FaceRing a T :=
  AddMonoidAlgebra.single (genericFaceEquation a S T) 1

abbrev chartFaceMonomial (a : Fin 29) (S : Finset (Fin 5)) : ChartRing a := faceMonomial a S Finset.univ

abbrev faceToSubface (a : Fin 29) {S T : Finset (Fin 5)} (h : S ⊆ T) : FaceRing a T →+* FaceRing a S :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (faceMonoidMap a h)

abbrev chartToFace (a : Fin 29) (S : Finset (Fin 5)) : ChartRing a →+* FaceRing a S :=
  faceToSubface a (Finset.subset_univ S)

local instance faceRingAlgebra (a : Fin 29) (S : Finset (Fin 5)) : Algebra (ChartRing a) (FaceRing a S) :=
  (chartToFace a S).toAlgebra

theorem faceToSubface_injective (a : Fin 29) {S T : Finset (Fin 5)} (h : S ⊆ T) :
    Function.Injective (faceToSubface a h) :=
  AddMonoidAlgebra.mapDomain_injective (f := faceMonoidMap a h)
    (fun _ _ h => Subtype.ext (congrArg (fun u : faceMonoid a S => u.val) h))

theorem chartToFace_injective (a : Fin 29) (S : Finset (Fin 5)) : Function.Injective (chartToFace a S) :=
  faceToSubface_injective a (Finset.subset_univ S)

private theorem singleton_power {M : Type*} [AddCommMonoid M] (x : M) (n : ℕ) :
    (AddMonoidAlgebra.single x (1 : ℂ))^n = AddMonoidAlgebra.single (n • x) 1 := by
  induction n with
  | zero => rw [pow_zero,zero_nsmul]; rfl
  | succ n ih => rw [pow_succ,ih,AddMonoidAlgebra.single_mul_single,one_mul,succ_nsmul]

private theorem faceEquation_isUnit (a : Fin 29) (S : Finset (Fin 5)) (F : faceMonoid a S)
    (hF : F.val = localizationCharacter a S) :
    IsUnit (AddMonoidAlgebra.single F (1 : ℂ)) := by
  have hInv : -(F : LatticeCharacter) ∈ faceMonoid a S := by
    intro i hi
    change 0 ≤ chartCharacterPowers a (-F.val) i
    rw [hF,chartCharacterPowers,mulVec_neg,Pi.neg_apply,
      ← chartCharacterPowers,chartCharacterPowers_localization]
    simp [hi]
  let y : faceMonoid a S := ⟨-F.val,hInv⟩
  have h : AddMonoidAlgebra.single F (1 : ℂ) * AddMonoidAlgebra.single y 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single,one_mul]
    have h' : F+y = 0 := Subtype.ext (add_neg_cancel _)
    rw [h']
    rfl
  exact ⟨Units.mkOfMulEqOne _ _ h,rfl⟩

private theorem exists_monomial_clearance (a : Fin 29) {S T : Finset (Fin 5)}
    (h : S ⊆ T) (u : faceMonoid a S) :
    ∃ n : ℕ, ∃ v : faceMonoid a T,
      u + n • faceMonoidMap a h (genericFaceEquation a S T) = faceMonoidMap a h v := by
  let delta (i : Fin 5) := -(chartCharacterPowers a u.val i)
  let n := ∑ i, (delta i).toNat
  let v : LatticeCharacter := fun i => u.val i + (n : ℤ)*localizationCharacter a S i
  have hv : v ∈ faceMonoid a T := by
    intro i _
    change 0 ≤ chartCharacterPowers a v i
    rw [chartCharacterPowers_shift]
    by_cases hi : i ∈ S
    · simpa [hi] using u.property i hi
    · rw [if_neg hi,mul_one]
      have hn := Finset.single_le_sum (f := fun j => (delta j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      have hn' : (Int.toNat (delta i) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      dsimp [delta] at hn'
      omega
  refine ⟨n,⟨v,hv⟩,Subtype.ext ?_⟩
  funext i
  rfl

/-- Restriction to a face really is inversion of the product of the
discarded affine coordinates. -/
theorem subfaceRing_isLocalization (a : Fin 29) {S T : Finset (Fin 5)} (h : S ⊆ T) :
    letI : Algebra (FaceRing a T) (FaceRing a S) := (faceToSubface a h).toAlgebra
    IsLocalization.Away (faceMonomial a S T) (FaceRing a S) := by
  classical
  let f := faceToSubface a h
  let p := faceMonomial a S T
  let x := f p
  have hX : x = AddMonoidAlgebra.single (faceMonoidMap a h (genericFaceEquation a S T)) 1 := by
    simp [x,f,p,faceMonomial]
  have hUnit : IsUnit x := hX ▸
    faceEquation_isUnit a S (faceMonoidMap a h (genericFaceEquation a S T)) rfl
  letI : Algebra (FaceRing a T) (FaceRing a S) := f.toAlgebra
  apply IsLocalization.Away.mk _ hUnit
  · intro s
    change ∃ n c, s*x^n = f c
    induction s using AddMonoidAlgebra.induction_on with
    | of u =>
      obtain ⟨n,v,hv⟩ := exists_monomial_clearance a h u
      refine ⟨n,AddMonoidAlgebra.single v 1,?_⟩
      change AddMonoidAlgebra.single u 1*x^n = f (AddMonoidAlgebra.single v 1)
      rw [hX,singleton_power,AddMonoidAlgebra.single_mul_single,mul_one,hv]
      simp [f]
    | add s t hs ht =>
      obtain ⟨n,y,hy⟩ := hs
      obtain ⟨m,z,hz⟩ := ht
      refine ⟨n+m,y*p^m+z*p^n,?_⟩
      calc
        _ = (s*x^n)*x^m + (t*x^m)*x^n := by rw [pow_add]; ring
        _ = _ := by rw [hy,hz,map_add,map_mul,map_mul,map_pow,map_pow]
    | smul r s hs =>
      obtain ⟨n,y,hy⟩ := hs
      refine ⟨n,r • y,?_⟩
      rw [smul_mul_assoc,hy]
      exact ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (faceMonoidMap a h)).toLinearMap.map_smul r y).symm
  · intro b c he
    obtain rfl := faceToSubface_injective a h he
    exact ⟨0,rfl⟩

theorem faceRing_isLocalization (a : Fin 29) (S : Finset (Fin 5)) :
    IsLocalization.Away (chartFaceMonomial a S) (FaceRing a S) :=
  subfaceRing_isLocalization a (Finset.subset_univ S)

#print axioms faceRing_isLocalization

end
end Mumford.Cubic.Toric
