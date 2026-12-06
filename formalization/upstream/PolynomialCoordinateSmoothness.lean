import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-! Relative smoothness of a smooth algebra at a generic polynomial coordinate. -/

namespace MumfordUpstream.GenericSmoothLine

open Algebra KaehlerDifferential
open scoped Polynomial TensorProduct nonZeroDivisors

universe u v

/-- A derivation taking the value 1 on the base coordinate makes an
absolutely formally smooth algebra formally smooth over the polynomial ring. -/
theorem formallySmooth_polynomial_of_derivation
    (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Algebra.FormallySmooth k A] (D : Derivation k A A)
    (hD : D (algebraMap k[X] A Polynomial.X) = 1) :
    Algebra.FormallySmooth k[X] A := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI g
  let : Algebra k B := ((algebraMap k[X] B).comp Polynomial.C).toAlgebra
  let : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ (g.restrictScalars k)
  let x : A := algebraMap k[X] A Polynomial.X
  let t : B := algebraMap k[X] B Polynomial.X
  have hf₀ (a : A) : Ideal.Quotient.mk I (f a) = g a :=
    DFunLike.congr_fun hf a
  let c : B := t - f x
  have hc : c ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have he : Ideal.Quotient.mk I t = g x := (g.commutes Polynomial.X).symm
    rw [show c = t - f x from rfl, map_sub, he, hf₀, sub_self]
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algHom f
  let ℓ : A →ₗ[A] I := LinearMap.toSpanSingleton A I ⟨c, hc⟩
  let d : Derivation k A I := ℓ.compDer D
  let f' : A →ₐ[k] B := liftOfDerivationToSquareZero I hI d
  have hX : f' x = t := by
    have hdx : d x = ⟨c, hc⟩ := by
      change ℓ (D x) = _
      rw [show D x = 1 from hD, LinearMap.toSpanSingleton_apply_one]
    change (d x : B) + f x = t
    rw [hdx]
    exact sub_add_cancel _ _
  have hpol : f'.toRingHom.comp (algebraMap k[X] A) = algebraMap k[X] B := by
    apply Polynomial.ringHom_ext
    · intro a
      change f' (algebraMap k[X] A (algebraMap k k[X] a)) =
        algebraMap k[X] B (algebraMap k k[X] a)
      rw [← IsScalarTower.algebraMap_apply k k[X] A a, ← IsScalarTower.algebraMap_apply k k[X] B a]
      exact f'.commutes a
    · exact hX
  let f₁ : A →ₐ[k[X]] B :=
    { f'.toRingHom with commutes' := fun p => DFunLike.congr_fun hpol p }
  refine ⟨f₁, AlgHom.ext (fun a => ?_)⟩
  change Ideal.Quotient.mk I (f' a) = g a
  exact (liftOfDerivationToSquareZero_mk_apply I hI d a).trans (hf₀ a)

/-- Over a characteristic zero field, the differential of a coordinate
is nonzero if its residue has not acquired a polynomial relation. -/
theorem differential_polynomial_coordinate_ne_zero (k L : Type u)
    [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [Algebra k[X] L] [IsScalarTower k k[X] L]
    (h : Function.Injective (algebraMap k[X] L)) :
    D k L (algebraMap k[X] L Polynomial.X) ≠ 0 := by
  let F := FractionRing k[X]
  let φ : F →+* L := IsFractionRing.lift h
  let : Algebra F L := φ.toAlgebra
  let : IsScalarTower k[X] F L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k[X] L x = φ (algebraMap k[X] F x)
    exact (IsFractionRing.lift_algebraMap h x).symm
  let : Algebra.EssFiniteType k[X] L := Algebra.EssFiniteType.of_comp k k[X] L
  let : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp k[X] F L
  let : Algebra.FormallySmooth k[X] F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors k[X])
  let : Algebra.FormallySmooth k[X] L := Algebra.FormallySmooth.comp k[X] F L
  have hinj : Function.Injective (mapBaseChange k k[X] L) := by
    apply (mapBaseChange k k[X] L).ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k k[X] L x).mp hx
    rw [show y = 0 from Subsingleton.elim _ _, map_zero] at hy
    exact hy.symm ▸ Submodule.zero_mem _
  intro hD
  have hzero : (1 : L) ⊗ₜ[k[X]] D k k[X] Polynomial.X = 0 := by
    apply hinj
    rw [mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hD, map_zero]
  let q : Ω[k[X]⁄k] →ₗ[k[X]] L :=
    (Algebra.linearMap k[X] L).comp (KaehlerDifferential.polynomialEquiv k).toLinearMap
  have h := congrArg (LinearMap.liftBaseChange L q) hzero
  simp [q] at h

/-- The generic-coordinate criterion in a local smooth algebra. -/
theorem formallySmooth_polynomial_of_injective_residue
    (k A : Type u) [Field k] [CharZero k] [CommRing A] [IsLocalRing A]
    [Algebra k A] [Algebra.FormallySmooth k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Algebra.EssFiniteType k (IsLocalRing.ResidueField A)]
    (h : Function.Injective (algebraMap k[X] (IsLocalRing.ResidueField A))) :
    Algebra.FormallySmooth k[X] A := by
  let L := IsLocalRing.ResidueField A
  let x := algebraMap k[X] A Polynomial.X
  have hD : D k L (algebraMap A L x) ≠ 0 := by
    change D k L (algebraMap A L (algebraMap k[X] A Polynomial.X)) ≠ 0
    rw [← IsScalarTower.algebraMap_apply k[X] A L]
    exact differential_polynomial_coordinate_ne_zero k L h
  let y := D k L (algebraMap A L x)
  have hy : LinearIndependent L (fun _ : Unit => y) := linearIndependent_unique_iff.mpr hD
  obtain ⟨q,hq⟩ := Module.exists_dual_forall_apply_eq_one
    (hy.linearIndepOn (s := (Set.univ : Set Unit)))
  let r : A →ₗ[A] L := Algebra.linearMap A L
  let v : Ω[A⁄k] →ₗ[A] L := (q.restrictScalars A).comp (KaehlerDifferential.map k k A L)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property r v IsLocalRing.residue_surjective
  let δ := l.compDer (D k A)
  have hδ : algebraMap A L (δ x) = 1 := by
    change r (l (D k A x)) = 1
    have he := LinearMap.congr_fun hl (D k A x)
    change r (l (D k A x)) = q (KaehlerDifferential.map k k A L (D k A x)) at he
    rw [KaehlerDifferential.map_D] at he
    exact he.trans (hq () (Set.mem_univ ()))
  have hunit : IsUnit (δ x) := (IsLocalRing.residue_ne_zero_iff_isUnit (δ x)).mp (hδ.trans_ne one_ne_zero)
  obtain ⟨u,hu⟩ := hunit
  let D₀ : Derivation k A A := (↑u⁻¹ : A) • δ
  apply formallySmooth_polynomial_of_derivation k A D₀
  change (↑u⁻¹ : A) * δ x = 1
  rw [← hu]
  exact Units.inv_mul u

/-- Every point above the generic point of the coordinate line is
relatively smooth when the affine source is smooth over the ground field. -/
theorem polynomial_isSmoothAt_of_generic
    (k A : Type u) [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A]
    (p : PrimeSpectrum A) (hp : Ideal.comap (algebraMap k[X] A) p.asIdeal = ⊥) :
    Algebra.IsSmoothAt k[X] p.asIdeal := by
  let S := Localization.AtPrime p.asIdeal
  let L := p.asIdeal.ResidueField
  have hi : Function.Injective (algebraMap k[X] L) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    ext x
    change algebraMap k[X] L x = 0 ↔ x ∈ (⊥ : Ideal k[X])
    rw [IsScalarTower.algebraMap_apply k[X] A L, Ideal.algebraMap_residueField_eq_zero, ← hp]
    rfl
  let : Algebra.EssFiniteType k S := inferInstanceAs (Algebra.EssFiniteType k (Localization p.asIdeal.primeCompl))
  let : Algebra.EssFiniteType k L := inferInstanceAs (Algebra.EssFiniteType k (S ⧸ IsLocalRing.maximalIdeal S))
  exact formallySmooth_polynomial_of_injective_residue k S hi

#print axioms polynomial_isSmoothAt_of_generic

end MumfordUpstream.GenericSmoothLine
