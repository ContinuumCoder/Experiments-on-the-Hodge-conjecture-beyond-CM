import MumfordUpstream.HeightOneNoPoles
import Mathlib.AlgebraicGeometry.FunctionField

/-! Extension of the actual sections of a factorial affine chart across a
closed subset that misses all height-one primes. -/

namespace MumfordUpstream.AffineLowCodimensionExtension

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R]

local notation "X" => (Spec (CommRingCat.of R))

/-- Sections on an affine open containing every height-one point extend
uniquely as global regular functions on the same affine scheme. -/
theorem existsUnique_sectionExtension
    (U : (X).Opens) [Nonempty U]
    (hU : ∀ x : PrimeSpectrum R, x.asIdeal.height = 1 → x ∈ U)
    (s : Γ(X, U)) :
    ∃! t : Γ(X, ⊤), (X).presheaf.map (homOfLE le_top : U ⟶ ⊤).op t = s := by
  let K := (X).functionField
  let A : CommRingCat := .of R
  let : Algebra R K := (StructureSheaf.toStalk R (genericPoint X)).hom.toAlgebra
  let : IsFractionRing R K := by
    convert! StructureSheaf.IsLocalization.to_stalk R (genericPoint X)
    delta IsFractionRing IsLocalization.AtPrime
    apply Eq.to_iff
    congr 1
    rw [genericPoint_eq_bot_of_affine]
    ext
    exact mem_nonZeroDivisors_iff_ne_zero
  let z : K := (X).germToFunctionField U s
  let : Nonempty (⊤ : (X).Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have htop (c : R) :
      (X).germToFunctionField ⊤ ((Scheme.ΓSpecIso A).inv c) = algebraMap R K c := rfl
  have hcoeff (x : PrimeSpectrum R) (c : R) :
      algebraMap ((X).presheaf.stalk x) K
        ((StructureSheaf.stalkIso R x) (algebraMap R (Localization.AtPrime x.asIdeal) c)) =
        algebraMap R K c := by
    change algebraMap ((X).presheaf.stalk x) K
      ((Spec.stalkIso A x).inv (algebraMap R _ c)) = _
    have h := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := A) x) c
    simp only [ConcreteCategory.comp_apply] at h
    exact (congrArg (algebraMap ((X).presheaf.stalk x) K) h).trans
      (((X).algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial
        ((Scheme.ΓSpecIso A).inv c)).trans (htop c))
  have hz : IsLocalization.IsInteger R z := by
    apply HeightOneNoPoles.isInteger_of_regular_at_heightOne
    intro P hP hp
    let x : PrimeSpectrum R := ⟨P, hP⟩
    let e := StructureSheaf.stalkIso R x
    let germ := (X).presheaf.germ U x (hU x hp) s
    obtain ⟨a,b,hab⟩ := IsLocalization.exists_mk'_eq P.primeCompl (e.symm germ)
    refine ⟨a,b,b.2,?_⟩
    have hcross := (IsLocalization.eq_mk'_iff_mul_eq.mp hab.symm)
    have hg := congrArg (fun w : Localization.AtPrime x.asIdeal =>
      algebraMap ((X).presheaf.stalk x) K (e w)) hcross
    simp only [map_mul, AlgEquiv.apply_symm_apply] at hg
    have hgerm : algebraMap ((X).presheaf.stalk x) K germ = z := by
      exact (X).algebraMap_germ_eq_germToFunctionField (hU x hp) s
    rw [hgerm, hcoeff x (b : R), hcoeff x a] at hg
    exact hg
  obtain ⟨r, hr⟩ := hz
  let t := (Scheme.ΓSpecIso A).inv r
  have ht : (X).presheaf.map (homOfLE le_top : U ⟶ ⊤).op t = s := by
    apply (X).germToFunctionField_injective U
    change ((X).presheaf.germ U _ _) ((X).presheaf.map (homOfLE le_top : U ⟶ ⊤).op t) = z
    rw [(X).presheaf.germ_res_apply]
    exact (htop r).trans hr
  refine ⟨t, ht, ?_⟩
  intro u hu
  exact map_injective_of_isIntegral X (homOfLE le_top) (hu.trans ht.symm)

#print axioms existsUnique_sectionExtension

end
end MumfordUpstream.AffineLowCodimensionExtension
