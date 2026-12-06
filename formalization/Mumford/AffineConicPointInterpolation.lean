import Mumford.LocalizedConicInterpolation
import Mumford.LocalizedQuadraticCover

/-! Interpolation joins two characters of the same marked affine conic
by a homomorphism to a localization of the parameter ring. -/

namespace Mumford

open Mumford.QuadraticCover
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] {ι : Type}

def affineConicRadicand (a b c : MvPolynomial ι k) : MvPolynomial (Option ι) k :=
  rename some a * X none ^ 2 + rename some b * X none + rename some c

theorem affineConicRadicand_aeval {R : Type*} [CommRing R] [Algebra k R]
    (a b c : MvPolynomial ι k) (v : Option ι → R) :
    aeval v (affineConicRadicand a b c) =
      aeval (v ∘ some) a * (v none)^2 + aeval (v ∘ some) b * v none + aeval (v ∘ some) c := by
  simp only [affineConicRadicand,map_add,map_mul,map_pow,aeval_X,aeval_rename]

def affineConicParameters {q d : MvPolynomial (Option ι) k}
    (χ : LocalizedRootAlgebra q d →ₐ[k] k) (i : ι) : k :=
  χ (algebraMap (MvPolynomial (Option ι) k) (LocalizedRootAlgebra q d) (X (some i)))

variable [CharZero k] [IsAlgClosed k]

theorem exists_interpolate_affineConicCharacters (a b c : MvPolynomial ι k)
    (m : MvPolynomial (Option ι) k)
    (χ₀ χ₁ : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[k] k)
    (h₀ : let z := affineConicParameters χ₀
      (eval z b)^2 - 4 * eval z a * eval z c ≠ 0)
    (h₁ : let z := affineConicParameters χ₁
      (eval z b)^2 - 4 * eval z a * eval z c ≠ 0) :
    ∃ (d : k[X]) (u : Localization.Away d)
      (F : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[k] Localization.Away u)
      (e₀ e₁ : Localization.Away u →ₐ[k] k),
      e₀.comp F = χ₀ ∧ e₁.comp F = χ₁ ∧
      (∀ f : k[X],
        e₀ (algebraMap (Localization.Away d) (Localization.Away u)
          (algebraMap k[X] (Localization.Away d) f)) = f.eval 0) ∧
      (∀ f : k[X],
        e₁ (algebraMap (Localization.Away d) (Localization.Away u)
          (algebraMap k[X] (Localization.Away d) f)) = f.eval 1) ∧
      ∀ j, affineConicParameters χ₀ j = affineConicParameters χ₁ j →
        F (algebraMap (MvPolynomial (Option ι) k) _ (X (some j))) =
          algebraMap k (Localization.Away u) (affineConicParameters χ₀ j) := by
  let q := affineConicRadicand a b c
  let L := LocalizedRootAlgebra q m
  let B := MvPolynomial (Option ι) k
  let v₀ (j : Option ι) := χ₀ (algebraMap B L (X j))
  let v₁ (j : Option ι) := χ₁ (algebraMap B L (X j))
  let f₀ := χ₀.comp (Algebra.algHom k (MvPolynomial (Option ι) k) L)
  let f₁ := χ₁.comp (Algebra.algHom k (MvPolynomial (Option ι) k) L)
  have hf₀ : f₀ = aeval v₀ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
    rfl
  have hf₁ : f₁ = aeval v₁ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
    rfl
  have hQ₀ : (χ₀ (localizedRoot q m)) ^ 2 = aeval v₀ q := by
    rw [← map_pow,localizedRoot_sq,← hf₀]
    rfl
  have hQ₁ : (χ₁ (localizedRoot q m)) ^ 2 = aeval v₁ q := by
    rw [← map_pow,localizedRoot_sq,← hf₁]
    rfl
  rw [affineConicRadicand_aeval] at hQ₀ hQ₁
  obtain ⟨d,z,x,w,e₀,e₁,hQ,hd₀,hd₁,hz₀,hz₁,hx₀,hw₀,hx₁,hw₁,hConst⟩ :=
    exists_localizedAffineConic_interpolation a b c (v₀ ∘ some) (v₁ ∘ some)
      (v₀ none) (χ₀ (localizedRoot q m)) (v₁ none) (χ₁ (localizedRoot q m)) h₀ h₁ hQ₀ hQ₁
  let S := Localization.Away d
  let v (j : Option ι) : S := j.elim x z
  let φ : B →ₐ[k] S := aeval v
  let u : S := φ m
  let T := Localization.Away u
  let j : S →ₐ[k] T := Algebra.algHom k S T
  have hφ₀ : e₀.comp φ = f₀ := by
    rw [hf₀]
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    cases i with
    | none => exact hx₀
    | some i => exact hz₀ i
  have hφ₁ : e₁.comp φ = f₁ := by
    rw [hf₁]
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    cases i with
    | none => exact hx₁
    | some i => exact hz₁ i
  have hu₀ : IsUnit (e₀ u) := by
    change IsUnit ((e₀.comp φ) m)
    rw [hφ₀]
    exact (localizedBase_isUnit q m).map χ₀
  have hu₁ : IsUnit (e₁ u) := by
    change IsUnit ((e₁.comp φ) m)
    rw [hφ₁]
    exact (localizedBase_isUnit q m).map χ₁
  let E₀ : T →ₐ[k] k := IsLocalization.Away.liftAlgHom u hu₀
  let E₁ : T →ₐ[k] k := IsLocalization.Away.liftAlgHom u hu₁
  have hE₀ (s : S) : E₀ (j s) = e₀ s := by
    change IsLocalization.Away.liftAlgHom u hu₀ (algebraMap S T s) = e₀ s
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hE₁ (s : S) : E₁ (j s) = e₁ s := by
    change IsLocalization.Away.liftAlgHom u hu₁ (algebraMap S T s) = e₁ s
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hw : (j w)^2 = (j.comp φ) q := by
    rw [← map_pow,AlgHom.comp_apply]
    congr 1
    rw [show φ q = _ from affineConicRadicand_aeval a b c v]
    exact hQ
  have hu : IsUnit ((j.comp φ) m) := IsLocalization.Away.algebraMap_isUnit u
  let F : L →ₐ[k] T := localizedRootLift q m (j.comp φ) (j w) hw hu
  refine ⟨d,u,F,E₀,E₁,?_,?_,?_,?_,?_⟩
  · apply localizedRootAlgHom_ext
    · intro h
      change E₀ (F (algebraMap B L h)) = χ₀ (algebraMap B L h)
      rw [localizedRootLift_base,AlgHom.comp_apply,hE₀]
      exact DFunLike.congr_fun hφ₀ h
    · change E₀ (F (localizedRoot q m)) = _
      rw [localizedRootLift_root,hE₀]
      exact hw₀
  · apply localizedRootAlgHom_ext
    · intro h
      change E₁ (F (algebraMap B L h)) = χ₁ (algebraMap B L h)
      rw [localizedRootLift_base,AlgHom.comp_apply,hE₁]
      exact DFunLike.congr_fun hφ₁ h
    · change E₁ (F (localizedRoot q m)) = _
      rw [localizedRootLift_root,hE₁]
      exact hw₁
  · intro f
    exact (hE₀ _).trans (hd₀ f)
  · intro f
    exact (hE₁ _).trans (hd₁ f)
  · intro i hi
    change F (algebraMap B L (X (some i))) = algebraMap k T (v₀ (some i))
    rw [localizedRootLift_base,AlgHom.comp_apply,show φ (X (some i)) = z i from aeval_X _ _,hConst i hi,
      j.commutes]
    rfl

#print axioms exists_interpolate_affineConicCharacters

end
end Mumford
