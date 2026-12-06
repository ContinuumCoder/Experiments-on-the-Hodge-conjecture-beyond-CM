import MumfordUpstream.AffineOrdinaryExteriorSections
import MumfordUpstream.AffineCartierNumeratorEmbedding
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import MumfordUpstream.AffineQuasiCoherentSectionExactness
import MumfordUpstream.PrincipalLogNumeratorKernel
import Mumford.CubicHypersurfaceTangentBasis
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! For an adapted principal chart, multiplication by the local equation
identifies the actual logarithmic module with the kernel of ordinary
exterior-form restriction to the smooth divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms MumfordUpstream.AffineQuasiCoherentSectionMaps
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option maxRecDepth 15000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

variable (A : Type) [CommRing A] [Algebra ℂ A]

theorem affineCartierLogNumeratorEmbedding_section (q : ℕ) (g : A) (hg : IsRegular g)
    (w : logNumeratorLattice (K := ℂ) q g) :
    (affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤)
      (affineLogNumeratorSection A q g hg w) = affineOrdinaryExteriorSection A q w.val := by
  rw [affineCartierLogNumeratorEmbedding_apply]
  let e := affineTopSectionAlgEquiv A
  let v := (affineTopLogNumeratorEquiv A q g).symm w
  change CubicProjectiveExteriorSections.nativeExteriorSection (affineComplexScheme A) q ⊤ v.val =
    CubicProjectiveExteriorSections.nativeExteriorSection (affineComplexScheme A) q ⊤
      (formsMap (CommAlgCat.ofHom e.symm.toAlgHom) q w.val)
  apply congrArg (CubicProjectiveExteriorSections.nativeExteriorSection (affineComplexScheme A) q ⊤)
  have h : (exteriorFormsEquivOfAlgEquiv e q) v.val = w.val :=
    congrArg Subtype.val ((affineTopLogNumeratorEquiv A q g).apply_symm_apply w)
  have hS := congrArg (exteriorFormsEquivOfAlgEquiv e q).symm h
  rw [LinearEquiv.symm_apply_apply] at hS
  exact hS

abbrev affineHypersurfaceFormRestriction (q : ℕ) (g : A) :=
  exteriorModuleSheafToPushforward (affineOverMap (IsScalarTower.toAlgHom ℂ A (hypersurfaceRing g))) q

variable {ι : Type} [Fintype ι] [LinearOrder ι]

private theorem affineCartierNumerator_restriction_zero (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (g : A) (hg : IsRegular g) (hNormal : D ℂ A g = b i) :
    affineCartierLogNumeratorEmbedding A q g hg ≫ affineHypersurfaceFormRestriction A q g = 0 := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis b
  apply hom_ext_of_sections (affineCartierLogModule_fromTilde_isIso A q g hg)
  apply ConcreteCategory.hom_ext
  intro s
  obtain ⟨w, rfl⟩ := (affineLogNumeratorSection_bijective A q g hg).surjective s
  change (affineHypersurfaceFormRestriction A q g).val.app (op ⊤)
        ((affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤)
          (affineLogNumeratorSection A q g hg w)) = 0
  rw [affineCartierLogNumeratorEmbedding_section, affineExteriorModuleToPushforward_section]
  rw [(mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero b i q g hNormal w.val).mp w.property]
  exact affineOrdinaryExteriorSection_zero (hypersurfaceRing g) q

def affineCartierNumeratorRestriction (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (g : A) (hg : IsRegular g) (hNormal : D ℂ A g = b i) :
    ShortComplex (Spec (CommRingCat.of A)).Modules :=
  ShortComplex.mk (affineCartierLogNumeratorEmbedding A q g hg)
    (affineHypersurfaceFormRestriction A q g) (affineCartierNumerator_restriction_zero A b i q g hg hNormal)

theorem affineCartierNumeratorRestriction_shortExact (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (g : A) (hg : IsRegular g) (hNormal : D ℂ A g = b i) :
    (affineCartierNumeratorRestriction A b i q g hg hNormal).ShortExact := by
  let G := moduleSpecΓFunctor (R := CommRingCat.of A)
  let B := hypersurfaceRing g
  let S := affineCartierNumeratorRestriction A b i q g hg hNormal
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis b
  let b' := hypersurfaceTangentBasis b i g hNormal
  have h₁ : IsIso S.X₁.fromTildeΓ := affineCartierLogModule_fromTilde_isIso A q g hg
  have h₂ : IsIso S.X₂.fromTildeΓ := affineExteriorModule_fromTilde_isIso A b q
  have h₃ : IsIso S.X₃.fromTildeΓ := by
    let : IsIso (exteriorModuleSheaf (affineOver B) q).fromTildeΓ :=
      affineExteriorModule_fromTilde_isIso B b' q
    exact isIso_fromTildeΓ_pushforward (CommRingCat.ofHom (algebraMap A B)) _
  apply shortExact_of_sections S h₁ h₂ h₃
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro w
    obtain ⟨v,rfl⟩ := (affineOrdinaryExteriorSection_bijective A b q).surjective w
    change (affineHypersurfaceFormRestriction A q g).val.app (op ⊤)
        (affineOrdinaryExteriorSection A q v) = 0 ↔
      ∃ a : Γ(affineCartierLogModule A q g hg,⊤),
        (affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤) a = affineOrdinaryExteriorSection A q v
    rw [affineExteriorModuleToPushforward_section]
    have hB := affineOrdinaryExteriorSection_bijective B b' q
    have hA := affineOrdinaryExteriorSection_bijective A b q
    constructor
    · intro hv
      have hz := hB.injective (hv.trans (affineOrdinaryExteriorSection_zero B q).symm)
      have H := (mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero b i q g hNormal v).mpr hz
      exact ⟨affineLogNumeratorSection A q g hg ⟨v,H⟩, affineCartierLogNumeratorEmbedding_section A q g hg _⟩
    · rintro ⟨a,ha⟩
      obtain ⟨u,rfl⟩ := (affineLogNumeratorSection_bijective A q g hg).surjective a
      rw [affineCartierLogNumeratorEmbedding_section] at ha
      have h := hA.injective ha
      rw [← h, (mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero b i q g hNormal u.val).mp u.property]
      exact affineOrdinaryExteriorSection_zero B q
  · intro a d h
    obtain ⟨u,rfl⟩ := (affineLogNumeratorSection_bijective A q g hg).surjective a
    obtain ⟨v,rfl⟩ := (affineLogNumeratorSection_bijective A q g hg).surjective d
    change (affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤) _ =
      (affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤) _ at h
    rw [affineCartierLogNumeratorEmbedding_section,affineCartierLogNumeratorEmbedding_section] at h
    exact congrArg (affineLogNumeratorSection A q g hg)
      (Subtype.ext ((affineOrdinaryExteriorSection_bijective A b q).injective h))
  · intro s
    have hs : s ∈ Set.range (affineOrdinaryExteriorSection B q) :=
      (affineOrdinaryExteriorSection_bijective B b' q).surjective s
    obtain ⟨v,rfl⟩ := hs
    obtain ⟨w,hw⟩ := hypersurfaceRestriction_surjective b q g v
    refine ⟨affineOrdinaryExteriorSection A q w, ?_⟩
    exact (affineExteriorModuleToPushforward_section A (B := B) q w).trans
      (congrArg (affineOrdinaryExteriorSection B q) hw)

#print axioms affineCartierLogNumeratorEmbedding_section
#print axioms affineCartierNumeratorRestriction_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
