import MumfordUpstream.AlgebraicConormalKernelRestriction
import Mumford.CubicLogNumeratorFlat
import Mumford.RegularPrincipalIdealDescent
import OAI.AlgebraicGeometry.Crystalline.Cohomology.BaseAffine.SectionTowers
import OAI.NumberTheory.PadicHodge.IntegralComparison.BasisSheafificationUnit
import OAI.NumberTheory.PadicHodge.IntegralComparison.Module.SheafificationUnit
import Mathlib.RingTheory.Localization.BaseChange

/-! Localization of the actual affine conormal kernel computes the
sections of its associated logarithmic sheaf on principal opens. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.BaseAffine.SectionTowers.BaseAffineSectionTowers
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.NumberTheory.PadicHodge.IntegralComparison
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (A : Type) [CommRing A] [Algebra ℂ A]

private abbrev Z := affineComplexScheme A
private abbrev F (q : ℕ) (t : A) := kernel (conormalWedgePresheaf (Z A) (affineDivisorSchemeInclusion A t) q)
private abbrev X := Spec (.of A)
private abbrev S (q : ℕ) (t : A) := (AlgebraSheafScalars.presheaves A (Affine.ModuleScalars.base A)).obj (F A q t)

local instance (U : (X A).Opens) : Algebra ℂ Γ(X A,U) := specSectionScalarAlgebra (Z A).hom U
local instance (U : (X A).Opens) : Algebra A Γ(X A,U) := coordinateAlgebra A U
local instance (U : (X A).Opens) : IsScalarTower ℂ A Γ(X A,U) := tower ℂ A U

omit [Algebra ℂ A] in
private theorem coordinateAlgebra_eq_structure (U : (X A).Opens) :
    coordinateAlgebra A U = StructureSheaf.openAlgebra A (op U) := by
  apply Algebra.algebra_ext
  intro a
  change OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.sectionBaseMap
    A (Affine.ModuleScalars.base A) U a = _
  rw [Affine.ModuleScalars.baseMap]
  exact ConcreteCategory.congr_hom (Scheme.toOpen_eq (CommRingCat.of A) U).symm a

private theorem localization_of_algebra_eq {R B : Type} [CommRing R] [CommRing B]
    (S : Submonoid R) (a b : Algebra R B) (h : a = b)
    (hb : letI := b; IsLocalization S B) : letI := a; IsLocalization S B := h.symm ▸ hb

omit [Algebra ℂ A] in
private theorem coordinateAlgebra_principal_localization (a : A) :
    IsLocalization.Away a Γ(X A, PrimeSpectrum.basicOpen a) :=
  localization_of_algebra_eq (Submonoid.powers a) _ _ (coordinateAlgebra_eq_structure A (PrimeSpectrum.basicOpen a))
    (StructureSheaf.IsLocalization.to_basicOpen A a)

omit [Algebra ℂ A] in
private theorem affineCoordinateMap_top : algebraMap A Γ(X A,⊤) = (Scheme.ΓSpecIso (.of A)).inv.hom := by
  change sectionBaseMap A (Affine.ModuleScalars.base A) ⊤ = _
  rw [Affine.ModuleScalars.baseMap]
  have h : (X A).presheaf.map ((⊤ : (X A).Opens).leTop).op = 𝟙 _ := by
    rw [Subsingleton.elim ((⊤ : (X A).Opens).leTop).op (𝟙 (op (⊤ : (X A).Opens)))]
    exact (X A).presheaf.map_id _
  rw [h]
  rfl

private theorem affineCoordinateMap_restrict (U : (X A).Opens) :
    let f := (U.leTop).op
    (sectionRestriction (Z A) f).toRingHom.comp (algebraMap A Γ(X A,⊤)) = algebraMap A Γ(X A,U) := by
  intro f
  exact RingHom.ext (sectionBaseMap_naturality A (Affine.ModuleScalars.base A) f)

private theorem affineConormalIdeal_span (t : A) (U : (X A).affineOpens) :
    conormalIdeal (Z A) (affineDivisorSchemeInclusion A t) (op U.1) =
      Ideal.span {algebraMap A Γ(X A,U.1) t} := by
  let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let c := affineDivisorSchemeInclusion A t
  let f := (U.1.leTop).op
  have htop : c.ker.ideal T = Ideal.span {algebraMap A Γ(X A,⊤) t} := by
    rw [Scheme.Hom.ker_apply, affineCoordinateMap_top A]
    exact affineTopConormalIdeal_principal A t
  change RingHom.ker (c.app U.1).hom = _
  rw [← Scheme.Hom.ker_apply c U, ← c.ker.map_ideal (U := U) (V := T) (le_top : U.1 ≤ ⊤),
    htop, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun a : Γ(X A,U.1) => Ideal.span {a}) (DFunLike.congr_fun (affineCoordinateMap_restrict A U.1) t)

private def affineConormalCoordinateFrame (q : ℕ) (t : A) (U : (X A).affineOpens)
    (ht : IsRegular (algebraMap A Γ(X A,U.1) t)) :
    (logNumeratorLattice (K := ℂ) q (algebraMap A Γ(X A,U.1) t)).restrictScalars A ≃ₗ[A]
      (S A q t).obj (op U.1) := by
  let B := Γ(X A,U.1)
  let c := affineDivisorSchemeInclusion A t
  let e := conormalKernelSectionEquiv (Z A) c q (op U.1) (algebraMap A B t)
    (affineConormalIdeal_span A t U) ht
  exact { toEquiv := e.toEquiv
          map_add' := e.map_add
          map_smul' := fun a w => e.map_smul (algebraMap A B a) w }

private def affineConormalCoordinateMap (q : ℕ) (t : A) (U : (X A).affineOpens)
    (ht : IsRegular (algebraMap A Γ(X A,U.1) t)) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] (S A q t).obj (op U.1) :=
  (affineConormalCoordinateFrame A q t U ht).toLinearMap.comp (logNumeratorRestriction (K := ℂ) q t)

private theorem affineConormalCoordinateMap_top_bijective (q : ℕ) (t : A) :
    let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
    ∀ hr : IsRegular (algebraMap A Γ(X A,⊤) t),
      Function.Bijective (affineConormalCoordinateMap A q t T hr) := by
  intro T hr
  let B := Γ(X A,⊤)
  let e := (affineTopSectionAlgEquiv A).symm
  have he (x : A) : e x = algebraMap A B x := (DFunLike.congr_fun (affineCoordinateMap_top A) x).symm
  have h : Function.Bijective (logNumeratorRestriction (K := ℂ) (B := B) q t) := by
    have hd : IsScalarTower.toAlgHom ℂ A B = e.toAlgHom := AlgHom.ext (fun x => (he x).symm)
    have hEq (w : logNumeratorLattice (K := ℂ) q t) :
        ((logNumeratorRestriction (K := ℂ) (B := B) q t) w).val =
          ((logNumeratorEquivOfAlgEquiv e q t) w).val := by
      change coefficientExteriorMap ℂ A B q w.val = formsMap (CommAlgCat.ofHom e.toAlgHom) q w.val
      have h := LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) w.val
      change coefficientExteriorMap ℂ A B q w.val = formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A B)) q w.val at h
      exact h.trans (congrArg (fun f => formsMap (CommAlgCat.ofHom f) q w.val) hd)
    let i := logNumeratorEquivOfAlgEquiv e q t
    refine ⟨fun w v hv => i.injective (Subtype.ext ((hEq w).symm.trans ((congrArg Subtype.val hv).trans (hEq v)))),?_⟩
    intro v
    have hE : e t = algebraMap A B t := he t
    have hv : v.val ∈ logNumeratorLattice (K := ℂ) q (e t) := by rw [hE]; exact v.property
    obtain ⟨w,hw⟩ := i.surjective ⟨v.val,hv⟩
    exact ⟨w,Subtype.ext ((hEq w).trans (congrArg Subtype.val hw))⟩
  exact (affineConormalCoordinateFrame A q t T hr).bijective.comp h

private theorem affineConormalCoordinateMap_principal_localized [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t a : A) :
    let U : (X A).affineOpens := ⟨PrimeSpectrum.basicOpen a, IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) a⟩
    ∀ hr : IsRegular (algebraMap A Γ(X A,U.1) t),
      IsLocalizedModule (Submonoid.powers a) (affineConormalCoordinateMap A q t U hr) := by
  intro U hr
  let B := Γ(X A,U.1)
  let : IsLocalization.Away a B := coordinateAlgebra_principal_localization A a
  let : Algebra.Etale A B := Algebra.Etale.of_isLocalizationAway a
  let r := logNumeratorRestriction (K := ℂ) (B := B) q t
  let : IsLocalizedModule (Submonoid.powers a) r := (isLocalizedModule_iff_isBaseChange _ B _).mpr
    (logNumeratorRestriction_isBaseChange (K := ℂ) (B := B) q t)
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers a) r (affineConormalCoordinateFrame A q t U hr)

private theorem affineConormalCoordinateMap_natural (q : ℕ) (t : A) (U : (X A).affineOpens)
    (h₀ : IsRegular (algebraMap A Γ(X A,⊤) t)) (h₁ : IsRegular (algebraMap A Γ(X A,U.1) t)) :
    let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
    ((S A q t).map U.1.leTop.op).hom.comp (affineConormalCoordinateMap A q t T h₀) =
      affineConormalCoordinateMap A q t U h₁ := by
  intro T
  ext w
  let R := Γ(X A,⊤)
  let B := Γ(X A,U.1)
  let f := U.1.leTop.op
  let Z₀ := Z A
  let c := affineDivisorSchemeInclusion A t
  let : Algebra R B := (sectionRestriction Z₀ f).toRingHom.toAlgebra
  let : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z₀ f).commutes x).symm)
  let : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq (fun x => (DFunLike.congr_fun (affineCoordinateMap_restrict A U.1) x).symm)
  let t₀ := algebraMap A R t
  let t₁ := algebraMap A B t
  have he : sectionRestriction Z₀ f t₀ = t₁ := DFunLike.congr_fun (affineCoordinateMap_restrict A U.1) t
  have hI₀ : conormalIdeal Z₀ c (op ⊤) = Ideal.span {t₀} := affineConormalIdeal_span A t T
  have hI₁ : conormalIdeal Z₀ c (op U.1) = Ideal.span {t₁} := affineConormalIdeal_span A t U
  have hI' : conormalIdeal Z₀ c (op U.1) = Ideal.span {sectionRestriction Z₀ f t₀} := by rw [he]; exact hI₁
  have hreg : IsRegular (sectionRestriction Z₀ f t₀) := he.symm ▸ h₁
  let u := logNumeratorRestriction (K := ℂ) (B := R) q t w
  have hR := conormalKernelSectionEquiv_restrict Z₀ c q f t₀ hI₀ h₀ hI' hreg u
  change (F A q t).map f (conormalKernelSectionEquiv Z₀ c q (op ⊤) t₀ hI₀ h₀ u) =
    conormalKernelSectionEquiv Z₀ c q (op U.1) t₁ hI₁ h₁ (logNumeratorRestriction (K := ℂ) (B := B) q t w)
  refine hR.trans ?_
  apply conormalPresheafKernel_inclusion_injective Z₀ c q (op U.1)
  rw [conormalKernelSectionEquiv_inclusion, conormalKernelSectionEquiv_inclusion,
    principalConormalTensorFrame_apply, principalConormalTensorFrame_apply]
  apply congrArg₂ (TensorProduct.tmul B) (Subtype.ext he)
  change coefficientExteriorMap ℂ R B q (coefficientExteriorMap ℂ A R q w.val) =
    coefficientExteriorMap ℂ A B q w.val
  exact coefficientExteriorMap_comp_apply (K := ℂ) (B := R) (C := B) q w.val

private theorem affineConormalKernel_localizing [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) (a : A) :
    IsLocalizedModule (Submonoid.powers a) ((S A q t).map (PrimeSpectrum.basicOpen a).leTop.op).hom := by
  let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have ht₀ : IsRegular (algebraMap A Γ(X A,⊤) t) := by
    rw [affineCoordinateMap_top A]
    exact OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let U : (X A).affineOpens := ⟨PrimeSpectrum.basicOpen a, IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) a⟩
  let : IsLocalization.Away a Γ(X A,U.1) := coordinateAlgebra_principal_localization A a
  let : Module.Flat A Γ(X A,U.1) := IsLocalization.flat _ (Submonoid.powers a)
  have htu : IsRegular (algebraMap A Γ(X A,U.1) t) := Mumford.isRegular_algebraMap_of_flat ht
  let e := affineConormalCoordinateMap A q t T ht₀
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers a) e
    (affineConormalCoordinateMap_top_bijective A q t ht₀)).mp
  change IsLocalizedModule (Submonoid.powers a) (((S A q t).map U.1.leTop.op).hom.comp e)
  rw [affineConormalCoordinateMap_natural A q t U ht₀ htu]
  exact affineConormalCoordinateMap_principal_localized A q t a htu

/-- Every affine principal chart section of the conormal kernel
sheafification comes from a unique native logarithmic numerator. -/
theorem affineConormalKernelSheafificationUnit_isIso [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) :
    IsIso (Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤)) := by
  exact (Module.SheafificationUnit.scalar_isIso_iff A (Affine.ModuleScalars.base A) (F A q t) (op ⊤)).mp
    (BasisSheafificationUnit.Localizing.top (.of A) (S A q t) (affineConormalKernel_localizing A q t ht))

omit [Algebra ℂ A] in
private def affineScalarsIsoForModules (M : (X A).Modules) :
    (AlgebraSheafScalars.functor A (Affine.ModuleScalars.base A)).obj M ≅
      modulesSpecToSheaf.obj M := by
  refine (sheafToPresheaf _ _).preimageIso (NatIso.ofComponents (fun U => ?_) ?_)
  · let L := ((AlgebraSheafScalars.functor A (Affine.ModuleScalars.base A)).obj M).obj.obj U
    let R := (modulesSpecToSheaf.obj M).obj.obj U
    let e : L ≃ₗ[A] R := {
      toFun := fun w => w
      invFun := fun w => w
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a w => by
        let V : (X A).Opens := U.unop
        let w₀ : M.val.obj U := w
        let : Module Γ(X A,V) (M.val.obj U) := inferInstance
        change (@algebraMap A Γ(X A,V) _ _ (coordinateAlgebra A V) a) • w₀ =
          ((Scheme.ΓSpecIso (.of A)).inv ≫ (X A).presheaf.map V.leTop.op).hom a • w₀
        apply congrArg (fun x : Γ(X A,V) => x • w₀)
        have hx := congrArg (fun I : Algebra A Γ(X A,V) => @algebraMap A Γ(X A,V) _ _ I a)
          (coordinateAlgebra_eq_structure A V)
        exact hx.trans (ConcreteCategory.congr_hom (Scheme.toOpen_eq (CommRingCat.of A) V) a) }
    exact e.toModuleIso
  · intro U V i
    apply ConcreteCategory.hom_ext
    intro w
    rfl

/-- The actual affine Cartier log module is the associated module sheaf of
its global sections. Its localization maps are available on every principal open. -/
theorem affineCartierLogModule_fromTilde_isIso [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) : IsIso (affineCartierLogModule A q t ht).fromTildeΓ := by
  let M := (PresheafOfModules.sheafification (𝟙 (X A).ringCatSheaf.obj)).obj (F A q t)
  let e := (AlgebraSheafificationScalars.objectIso A (Affine.ModuleScalars.base A) (F A q t)).symm ≪≫
    Independent.LocalizingBasis.sheafIso (.of A) (S A q t) (affineConormalKernel_localizing A q t ht)
  let e' := modulesSpecToSheaf.mapIso (affineCartierLogModuleIsoSheafifiedKernel A q t ht) ≪≫
    (affineScalarsIsoForModules A M).symm ≪≫ e
  apply (isIso_fromTildeΓ_iff_isLocalizing _).mpr
  exact isLocalizing_of_iso e'.symm (isLocalizing_tilde _)

theorem affineLogNumeratorSection_bijective [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) : Function.Bijective (affineLogNumeratorSection A q t ht) := by
  let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
  let : IsIso (Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤)) :=
    affineConormalKernelSheafificationUnit_isIso A q t ht
  have hE : Function.Bijective (e.inv.val.app (op ⊤)) :=
    Function.bijective_iff_has_inverse.mpr ⟨e.hom.val.app (op ⊤),
      fun x => congrArg (fun f => f.val.app (op ⊤) x) e.inv_hom_id,
      fun x => congrArg (fun f => f.val.app (op ⊤) x) e.hom_inv_id⟩
  exact hE.comp
    ((ConcreteCategory.bijective_of_isIso (Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤))).comp
      (affineConormalKernelTopEquiv A q t ht).bijective)

abbrev affineLogTopSections (q : ℕ) (t : A) (ht : IsRegular t) :=
  ↥((affineCartierLogModule A q t ht).val.obj (op ⊤))

instance affineLogTopSections_moduleComplex (q : ℕ) (t : A) (ht : IsRegular t) :
    Module ℂ (affineLogTopSections A q t ht) := Module.compHom _ (algebraMap ℂ Γ(X A,⊤))

/-- The affine Cartier log module has exactly the native numerator
sections, with their complex scalar structure retained. -/
def affineLogNumeratorSectionEquiv [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) :
    (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ ≃ₗ[ℂ] affineLogTopSections A q t ht :=
  LinearEquiv.ofBijective {
    toFun := affineLogNumeratorSection A q t ht
    map_add' w v := by
      unfold affineLogNumeratorSection
      simp only [map_add]
    map_smul' a w := by
      let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
      let u := Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤)
      let L := affineConormalKernelTopEquiv A q t ht
      let s := algebraMap ℂ Γ(X A,⊤) a
      change e.inv.val.app (op ⊤) (u (L (a • w))) = s • e.inv.val.app (op ⊤) (u (L w))
      rw [map_smul]
      change e.inv.val.app (op ⊤) (u (s • L w)) = s • e.inv.val.app (op ⊤) (u (L w))
      rw [map_smul,map_smul]
  } (affineLogNumeratorSection_bijective A q t ht)

/-- The numerator identification is linear over the actual affine
coordinate ring, with the scalar action of the tilde adjunction. -/
def affineLogNumeratorSpecSectionsIso [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) :
    ModuleCat.of A (logNumeratorLattice (K := ℂ) q t) ≅
      moduleSpecΓFunctor.obj (affineCartierLogModule A q t ht) := by
  let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have ht₀ : IsRegular (algebraMap A Γ(X A,⊤) t) := by
    rw [affineCoordinateMap_top A]
    exact OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let z := affineConormalCoordinateMap A q t T ht₀
  let z₀ (w : logNumeratorLattice (K := ℂ) q t) : (F A q t).obj (op ⊤) := z w
  let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
  let u := Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤)
  let D := moduleSpecΓFunctor.obj (affineCartierLogModule A q t ht)
  let f : logNumeratorLattice (K := ℂ) q t →ₗ[A] D := {
    toFun := fun w => e.inv.val.app (op ⊤) (u (z₀ w))
    map_add' w v := by simp only [z₀,map_add]
    map_smul' a w := by
      let s : Γ(X A,⊤) := algebraMap A Γ(X A,⊤) a
      let H := (Scheme.ΓSpecIso (.of A)).inv ≫ (X A).presheaf.map
        ((⊤ : (X A).Opens).leTop).op
      change e.inv.val.app (op ⊤) (u (z₀ (a • w))) =
        H.hom a • e.inv.val.app (op ⊤) (u (z₀ w))
      have hz : z₀ (a • w) = s • z₀ w := z.map_smul a w
      have hs : s = H.hom a := by
        change (algebraMap A Γ(X A,⊤)) a = H.hom a
        rw [affineCoordinateMap_top A]
        have hh : (X A).presheaf.map ((⊤ : (X A).Opens).leTop).op = 𝟙 _ := by
          rw [Subsingleton.elim ((⊤ : (X A).Opens).leTop).op (𝟙 (op (⊤ : (X A).Opens)))]
          exact (X A).presheaf.map_id _
        dsimp only [H]
        rw [hh,Category.comp_id]
      rw [hz,map_smul,map_smul,hs]
    }
  have hE : Function.Bijective (e.inv.val.app (op ⊤)) :=
    Function.bijective_iff_has_inverse.mpr ⟨e.hom.val.app (op ⊤),
      fun x => congrArg (fun f => f.val.app (op ⊤) x) e.inv_hom_id,
      fun x => congrArg (fun f => f.val.app (op ⊤) x) e.hom_inv_id⟩
  let : IsIso u := affineConormalKernelSheafificationUnit_isIso A q t ht
  exact (LinearEquiv.ofBijective f (hE.comp ((ConcreteCategory.bijective_of_isIso u).comp
    (affineConormalCoordinateMap_top_bijective A q t ht₀)))).toModuleIso

private theorem logNumerator_ofEq_val {q : ℕ} {s t : A} (h : s = t)
    (w : (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ) :
    ((LinearEquiv.ofEq _ _ (congrArg (fun a : A =>
      (logNumeratorLattice (K := ℂ) q a).restrictScalars ℂ) h)).symm w).val = w.val := by
  cases h
  rfl

set_option maxHeartbeats 5000000 in
theorem affineLogNumeratorSpecSectionsIso_hom [Module.Free A Ω[A⁄ℂ]]
    (q : ℕ) (t : A) (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    (affineLogNumeratorSpecSectionsIso A q t ht).hom w = affineLogNumeratorSection A q t ht w := by
  let B := Γ(X A,⊤)
  let T : (X A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let e := (affineTopSectionAlgEquiv A).symm
  let c := affineDivisorSchemeInclusion A t
  have ht' : IsRegular (algebraMap A B t) := by
    rw [affineCoordinateMap_top A]
    exact OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  have htA : IsRegular (affineTopEquation A t) :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let v := affineConormalCoordinateMap A q t T ht' w
  let z := affineConormalKernelTopEquiv A q t ht w
  let I := affineCartierLogModuleIsoSheafifiedKernel A q t ht
  let u := Module.SheafificationUnit.unit ℂ (Z A) (F A q t) (op ⊤)
  change I.inv.val.app (op ⊤) (u v) = I.inv.val.app (op ⊤) (u z)
  apply congrArg (fun x => I.inv.val.app (op ⊤) (u x))
  apply conormalPresheafKernel_inclusion_injective (Z A) (affineDivisorSchemeInclusion A t) q (op ⊤)
  change (kernel.ι (conormalWedgePresheaf (Z A) c q)).app (op ⊤)
      (conormalKernelSectionEquiv (Z A) c q (op ⊤) (algebraMap A B t)
        (affineConormalIdeal_span A t T) ht' (logNumeratorRestriction (K := ℂ) (B := B) q t w)) =
    (kernel.ι (conormalWedgePresheaf (Z A) c q)).app (op ⊤)
      (conormalKernelSectionEquiv (Z A) c q (op ⊤) (affineTopEquation A t)
        (affineTopConormalIdeal_principal A t) htA ((affineTopLogNumeratorEquiv A q t).symm w))
  rw [conormalKernelSectionEquiv_inclusion, conormalKernelSectionEquiv_inclusion,
    principalConormalTensorFrame_apply, principalConormalTensorFrame_apply]
  refine congrArg₂ (TensorProduct.tmul B) (Subtype.ext ?_) ?_
  · exact DFunLike.congr_fun (affineCoordinateMap_top A) t
  · let e₀ := affineTopSectionAlgEquiv A
    have ht₀ : e₀ (affineTopEquation A t) = t :=
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.apply_symm_apply t
    have ha : IsScalarTower.toAlgHom ℂ A B = e.toAlgHom :=
      AlgHom.ext (fun x => DFunLike.congr_fun (affineCoordinateMap_top A) x)
    change coefficientExteriorMap ℂ A B q w.val = _
    have hv : coefficientExteriorMap ℂ A B q w.val = formsMap (CommAlgCat.ofHom e.toAlgHom) q w.val :=
      (LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) w.val).trans
        (congrArg (fun f => formsMap (CommAlgCat.ofHom f) q w.val) ha)
    refine hv.trans ?_
    change formsMap (CommAlgCat.ofHom e.toAlgHom) q w.val =
      formsMap (CommAlgCat.ofHom e.toAlgHom) q
        (((LinearEquiv.ofEq _ _ (congrArg (fun s : A =>
          (logNumeratorLattice (K := ℂ) q s).restrictScalars ℂ) ht₀)).symm w).val)
    exact congrArg (formsMap (CommAlgCat.ofHom e.toAlgHom) q) (logNumerator_ofEq_val A ht₀ w).symm

#print axioms affineLogNumeratorSpecSectionsIso
#print axioms affineLogNumeratorSpecSectionsIso_hom

#print axioms affineConormalIdeal_span
#print axioms affineConormalCoordinateMap
#print axioms affineConormalCoordinateMap_top_bijective
#print axioms affineConormalCoordinateMap_principal_localized
#print axioms affineConormalCoordinateMap_natural
#print axioms affineConormalKernelSheafificationUnit_isIso
#print axioms affineCartierLogModule_fromTilde_isIso
#print axioms affineLogNumeratorSection_bijective
#print axioms affineLogNumeratorSectionEquiv

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
