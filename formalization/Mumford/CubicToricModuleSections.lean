import Mumford.CubicToricFaceSections
import Mumford.CubicToricIdealLaurent
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Kernels
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence

/-! The native coefficient ideal modules and their Laurent expansions
on every face of the Newton scheme. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section
set_option maxHeartbeats 7700000
set_option backward.isDefEq.respectTransparency false

def witnessToricCoefficientModule (k : Fin 5) : witnessNewtonScheme.Modules :=
  SchemeIdealModule.BundleCycles.schemeIdealModule (witnessCoefficientImmersion k)

instance (k : Fin 5) : (witnessToricCoefficientModule k).IsQuasicoherent := by
  dsimp [witnessToricCoefficientModule,SchemeIdealModule.BundleCycles.schemeIdealModule]
  let X := witnessNewtonScheme
  let Z := witnessCoefficientSubscheme k
  let O := OAI.AlgebraicGeometry.DivisorClass.Chern.Line.Bundles.Construction.structureModule
  letI : (O X).IsQuasicoherent := (Line.Bundles.LineBundle.trivial X).isQuasicoherent
  letI : (O Z).IsQuasicoherent := (Line.Bundles.LineBundle.trivial Z).isQuasicoherent
  letI := Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent
    (witnessCoefficientImmersion k) (O Z)
  exact Quasicoherent.Kernels.module_quasicoherent_kernel _

theorem coefficientFaceRing_kernel (k : Fin 5) (S : NewtonFace) (x : Γ(witnessNewtonScheme, openFace S)) :
    x ∈ RingHom.ker ((witnessCoefficientImmersion k).app (openFace S)).hom ↔
      (faceSectionRingIso S).hom x ∈ toricCoefficientIdeal S k := by
  rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
  have h := ConcreteCategory.congr_hom (coefficientFaceSectionRingIso_quotient k S) x
  change (coefficientFaceSectionRingIso k S).hom ((witnessCoefficientImmersion k).app (openFace S) x) =
    (Ideal.Quotient.mk (toricCoefficientIdeal S k)) ((faceSectionRingIso S).hom x) at h
  rw [← h]
  exact ⟨fun he => by rw [he,map_zero],fun he =>
    (ConcreteCategory.bijective_of_isIso (coefficientFaceSectionRingIso k S).hom).1 (he.trans (map_zero _).symm)⟩

def toricCoefficientSectionExpansion (k : Fin 5) (S : NewtonFace) :
    Γ(witnessToricCoefficientModule k, openFace S) →+ (LatticeCharacter →₀ ℂ) where
  toFun x := (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear (witnessCoefficientImmersion k) (openFace S) x))).coeff
  map_zero' := by simp
  map_add' x y := by simp

theorem toricCoefficientSectionExpansion_injective (k : Fin 5) (S : NewtonFace) :
    Function.Injective (toricCoefficientSectionExpansion k S) :=
  AddMonoidAlgebra.coeff_injective.comp ((rayRingToLaurent_injective S).comp
    ((ConcreteCategory.bijective_of_isIso (faceSectionRingIso S).hom).1.comp
      (schemeIdealModuleSectionLinear_injective (witnessCoefficientImmersion k) (openFace S))))

def coefficientSupportsFace (k : Fin 5) (S : NewtonFace) (g : LatticeCharacter →₀ ℂ) : Prop :=
  ∀ u ∈ g.support, ∀ p ∈ S.val, rayThreshold k p ≤ characterPairing u p

theorem toricCoefficientSectionExpansion_support (k : Fin 5) (S : NewtonFace)
    (x : Γ(witnessToricCoefficientModule k, openFace S)) :
    coefficientSupportsFace k S (toricCoefficientSectionExpansion k S x) := by
  apply rayRingToLaurent_coeffIdeal_support
  exact (coefficientFaceRing_kernel k S _).mp
    (schemeIdealModuleSectionLinear_mem (witnessCoefficientImmersion k) (openFace S) x)

theorem exists_toricCoefficientSectionExpansion (k : Fin 5) (S : NewtonFace) (g : LatticeCharacter →₀ ℂ)
    (hg : coefficientSupportsFace k S g) :
    ∃ x : Γ(witnessToricCoefficientModule k, openFace S), toricCoefficientSectionExpansion k S x = g := by
  obtain ⟨Q,hQ,he⟩ := exists_coeffIdeal_of_laurent_support S k (AddMonoidAlgebra.ofCoeff g) hg
  let x := (faceSectionRingIso S).inv Q
  have hIso : (faceSectionRingIso S).hom x = Q :=
    ConcreteCategory.congr_hom (faceSectionRingIso S).inv_hom_id Q
  have hx := (coefficientFaceRing_kernel k S x).mpr (hIso.symm ▸ hQ)
  let s := (schemeIdealModuleSectionsIso (witnessCoefficientImmersion k) (openFace S)).inv ⟨x,hx⟩
  refine ⟨s,?_⟩
  change (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear (witnessCoefficientImmersion k) (openFace S) s))).coeff = g
  rw [schemeIdealModuleSectionLinear_apply,schemeIdealModuleSectionsIso_inv_apply]
  change (rayRingToLaurent S ((faceSectionRingIso S).hom x)).coeff = g
  rw [hIso,he]

theorem toricCoefficientSectionExpansion_restrict (k : Fin 5) {S T : NewtonFace} (h : S ≤ T)
    (x : Γ(witnessToricCoefficientModule k, openFace T)) :
    toricCoefficientSectionExpansion k S
      ((witnessToricCoefficientModule k).presheaf.map (homOfLE (openFace_le h)).op x) =
      toricCoefficientSectionExpansion k T x := by
  let φ := witnessCoefficientImmersion k
  let m := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion φ
  change (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear φ (openFace S) ((witnessToricCoefficientModule k).presheaf.map
      (homOfLE (openFace_le h)).op x)))).coeff =
    (rayRingToLaurent T ((faceSectionRingIso T).hom (schemeIdealModuleSectionLinear φ (openFace T) x))).coeff
  rw [schemeIdealModuleSectionLinear_apply,schemeIdealModuleSectionLinear_apply]
  erw [schemeIdealModuleInclusion_restrict φ (openFace_le h) x]
  have he := ConcreteCategory.congr_hom (faceSectionRingIso_restrict h) (m.app (openFace T) x)
  change (faceSectionRingIso S).hom (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op
      (m.app (openFace T) x)) = (rayRingRestriction h) ((faceSectionRingIso T).hom (m.app (openFace T) x)) at he
  rw [he,← RingHom.comp_apply,rayRingToLaurent_restrict]

#print axioms exists_toricCoefficientSectionExpansion
#print axioms toricCoefficientSectionExpansion_restrict

end
end Mumford.Cubic.Toric
