import Mumford.CubicLogObstructionAlgEquiv
import MumfordUpstream.AlgebraicCartierLogKernel
import MumfordUpstream.AffineSchemeImageFlatBaseChange
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModuleGenerator

/-! The principal-equation description of the conormal obstruction
on the actual affine scheme of a complex coefficient ring. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (A : Type) [CommRing A] [Algebra ℂ A]

def affineComplexScheme : Over complexBase :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

/-- The canonical affine comparison is an isomorphism of complex
algebras for the scalar structure furnished by the scheme. -/
def affineTopSectionAlgEquiv :
    letI := specSectionScalarAlgebra (affineComplexScheme A).hom ⊤
    sectionRing (affineComplexScheme A) (op ⊤) ≃ₐ[ℂ] A where
  toRingEquiv := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  commutes' c := by
    let f := CommRingCat.ofHom (algebraMap ℂ A)
    have h := Scheme.ΓSpecIso_naturality f
    have he : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map f).appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom = f := by
      rw [h, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom he c

def affineDivisorSchemeInclusion (t : A) :
    Spec (.of (A ⧸ Ideal.span {t})) ⟶ (affineComplexScheme A).left :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))

def affineTopEquation (t : A) : sectionRing (affineComplexScheme A) (op ⊤) :=
  (Scheme.ΓSpecIso (.of A)).inv t

theorem affineTopConormalIdeal_principal (t : A) :
    conormalIdeal (affineComplexScheme A) (affineDivisorSchemeInclusion A t) (op ⊤) =
      Ideal.span {affineTopEquation A t} := by
  change RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).appTop.hom = _
  rw [specMapKerTop, Ideal.mk_ker]
  let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  change (Ideal.span {t}).comap e.toRingHom = Ideal.span {e.symm t}
  calc
    _ = (Ideal.span {t}).map e.symm.toRingHom := by
      apply le_antisymm
      · intro x hx
        change e x ∈ Ideal.span {t} at hx
        have hs := Ideal.mem_map_of_mem e.symm.toRingHom hx
        change e.symm (e x) ∈ _ at hs
        simpa only [e.symm_apply_apply] using hs
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change e (e.symm x) ∈ Ideal.span {t}
        rwa [e.apply_symm_apply]
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]; rfl

theorem affineDivisorSchemeInclusion_regularPrincipal (t : A) (ht : IsRegular t) :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (affineDivisorSchemeInclusion A t) := by
  intro x
  let : IsAffine (affineComplexScheme A).left := inferInstanceAs (IsAffine (Spec (.of A)))
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, affineTopEquation A t, ?_, ?_⟩
  · exact RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  · exact affineTopConormalIdeal_principal A t

private instance affineDivisorSchemeInclusion_quasiCompact (t : A) :
    QuasiCompact (affineDivisorSchemeInclusion A t) := by
  unfold affineDivisorSchemeInclusion
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  infer_instance

theorem affineDivisorSchemeInclusion_invertible (t : A) (ht : IsRegular t) :
    Invertible.Scheme.Modules.IsInvertible
      (Scheme.SchemeIdealModule.BundleCycles.schemeIdealModule (affineDivisorSchemeInclusion A t)) := by
  classical
  let L := Cartier.IdealBundle.Cycles.cartierIdealLineBundle (affineDivisorSchemeInclusion A t)
    (affineDivisorSchemeInclusion_regularPrincipal A t ht)
  let X := (affineComplexScheme A).left
  choose U hU frame using L.locallyTrivial
  refine ⟨X, U, top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩), ?_⟩
  intro x
  exact ⟨((AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app L.sheaf) ≪≫
    Classical.choice (frame x)⟩

def affineCartierLogModule (q : ℕ) (t : A) (ht : IsRegular t) : (affineComplexScheme A).left.Modules :=
  cartierLogModule (affineComplexScheme A) (affineDivisorSchemeInclusion A t) q
    (affineDivisorSchemeInclusion_invertible A t ht)

private def affineIdealTrivialization (t : A) (ht : IsRegular t) :
    Scheme.SchemeIdealModule.BundleCycles.schemeIdealModule (affineDivisorSchemeInclusion A t) ≅
      Invertible.Scheme.Modules.unitObj (affineComplexScheme A).left := by
  let X := (affineComplexScheme A).left
  let : IsAffine X := inferInstanceAs (IsAffine (Spec (.of A)))
  let f := affineDivisorSchemeInclusion A t
  let I := Scheme.SchemeIdealModule.BundleCycles.schemeIdealModule f
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let tΓ := affineTopEquation A t
  have hI : RingHom.ker f.appTop.hom = Ideal.span {tΓ} := affineTopConormalIdeal_principal A t
  have hreg : IsRegular tΓ := RegularRingEquiv.BundleCycles.regular_ringEquiv
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let s := Affine.OpenPrincipalIdealModule.BundleCycles.affineOpenPrincipalIdealSection f U tΓ hI
  let φ := Module.SectionHom.BundleCycles.moduleSectionHom I s
  have hφ : IsIso φ := by
    apply Scheme.ModuleBasisIso.BundleCycles.schemeModule_isIso_of_basis φ (isBasis_basicOpen X)
    rintro V ⟨r,rfl⟩
    have hs : (Scheme.SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion f).app ⊤ s = tΓ :=
      Affine.OpenPrincipalIdealModule.BundleCycles.affineOpenPrincipalIdealSection_image f U tΓ hI
    apply Scheme.IdealModuleGenerator.BundleCycles.schemeIdealSectionHom_bijective f s
    · rw [hs]
      exact Affine.OpenPrincipalIdealRestriction.BundleCycles.affinePrincipal_regular_restriction tΓ hreg r
    · rw [hs]
      exact Affine.OpenPrincipalIdealRestriction.BundleCycles.affinePrincipal_kernel_restriction f tΓ hI r
  exact (asIso φ).symm

def affinePoleLineIsoUnit (t : A) (ht : IsRegular t) :
    poleLine (affineComplexScheme A) (affineDivisorSchemeInclusion A t) ≅
      𝟙_ (affineComplexScheme A).left.Modules :=
  Dual.Scheme.Modules.dualIsoObj (affineIdealTrivialization A t ht).symm ≪≫
    Dual.Scheme.Modules.dualUnitObjIso ≪≫ (TensorSections.monoidalUnitObjIso _).symm

/-- On an actual principal affine chart the logarithmic module is
the sheafification of the corresponding native conormal kernels. -/
def affineCartierLogModuleIsoSheafifiedKernel (q : ℕ) (t : A) (ht : IsRegular t) :
    affineCartierLogModule A q t ht ≅
      (PresheafOfModules.sheafification (𝟙 (affineComplexScheme A).left.ringCatSheaf.obj)).obj
        (Limits.kernel (conormalWedgePresheaf (affineComplexScheme A)
          (affineDivisorSchemeInclusion A t) q)) :=
  cartierLogModuleIsoSheafifiedKernel _ _ q _ (affinePoleLineIsoUnit A t ht)

/-- Native logarithmic numerators in the ring of sections of the
affine scheme agree with the numerators in its original coordinate ring. -/
def affineTopLogNumeratorEquiv (q : ℕ) (t : A) :
    letI := specSectionScalarAlgebra (affineComplexScheme A).hom ⊤
    (Mumford.Cubic.logNumeratorLattice (K := ℂ) q (affineTopEquation A t)).restrictScalars ℂ ≃ₗ[ℂ]
      (Mumford.Cubic.logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ := by
  letI := specSectionScalarAlgebra (affineComplexScheme A).hom ⊤
  let e := affineTopSectionAlgEquiv A
  have h : e (affineTopEquation A t) = t :=
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.apply_symm_apply t
  exact (Mumford.Cubic.logNumeratorEquivOfAlgEquiv e q (affineTopEquation A t)).trans
    (LinearEquiv.ofEq _ _ (congrArg (fun z : A =>
      (Mumford.Cubic.logNumeratorLattice (K := ℂ) q z).restrictScalars ℂ) h))

#print axioms affineTopSectionAlgEquiv
#print axioms affineTopConormalIdeal_principal
#print axioms affineCartierLogModule
#print axioms affineCartierLogModuleIsoSheafifiedKernel
#print axioms affineTopLogNumeratorEquiv

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
