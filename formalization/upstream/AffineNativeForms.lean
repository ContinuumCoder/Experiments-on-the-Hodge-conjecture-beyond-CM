import MumfordUpstream.NativeGlobalFormPullback
import MumfordUpstream.ProperAffineValuativeLift
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Forms

/-! The global pullback of degree-k differential sheaves on local affine
schemes is exactly the exterior differential of the coefficient map. -/

namespace MumfordUpstream.AffineNativeForms

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.NativeGlobalFormPullback MumfordUpstream.ProperAffineValuativeLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

abbrev affineOver (B : Type) [CommRing B] [Algebra ℂ B] : Over complexBase :=
  Over.mk (complexStructure B)

def affineOverMap {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (f : B →ₐ[ℂ] C) : affineOver C ⟶ affineOver B :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ complexStructure B =
      complexStructure C
    unfold complexStructure
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext z
    exact f.commutes z)

theorem affineOverMap_comp {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ C] [Algebra ℂ D] (f : B →ₐ[ℂ] C) (g : C →ₐ[ℂ] D) :
    affineOverMap (g.comp f) = affineOverMap g ≫ affineOverMap f := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

def specGlobalAlgEquiv (B : Type) [CommRing B] [Algebra ℂ B] :
    Γ((affineOver B).left, ⊤) ≃ₐ[ℂ] B := by
  let e := Scheme.ΓSpecIso (.of B)
  refine { RingEquiv.ofBijective e.hom.hom
    ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance) with commutes' := ?_ }
  intro z
  change e.hom ((Spec.map (CommRingCat.ofHom (algebraMap ℂ B))).appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv z)) = algebraMap ℂ B z
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ B))) z
  change e.inv (algebraMap ℂ B z) =
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv z) at h
  rw [← h]
  exact ConcreteCategory.congr_hom e.inv_hom_id (algebraMap ℂ B z)

def rawAffineDegreeIso (X : Over complexBase) (k : ℕ) :
    RawSection X (k : ℤ) ≅ ModuleCat.of ℂ (Algebraic.Forms.Form Γ(X.left, ⊤) k) :=
  ((Algebraic.Sheaves.deRhamPresheafOfComplexes X).obj (op ⊤)).extendXIso
    (ComplexShape.embeddingUpIntGE 0) (by simp [ComplexShape.embeddingUpIntGE])

theorem rawAffineDegreeIso_pullback {X Y : Over complexBase} (f : X ⟶ Y) (k : ℕ) :
    rawSectionPullback f (k : ℤ) ≫ (rawAffineDegreeIso X k).hom =
      (rawAffineDegreeIso Y k).hom ≫ ModuleCat.ofHom
        (Algebraic.Forms.pullback (Algebraic.Sheaves.sectionPullback f ⊤) k) := by
  let e := ComplexShape.embeddingUpIntGE 0
  let p := Algebraic.Forms.complexPullback (Algebraic.Sheaves.sectionPullback f ⊤)
  have hk : e.f k = (k : ℤ) := by simp [e, ComplexShape.embeddingUpIntGE]
  change (HomologicalComplex.extendMap p e).f (k : ℤ) ≫ _ = _
  rw [HomologicalComplex.extendMap_f p e hk]
  let ix := (Algebraic.Forms.algebraicDeRhamComplex Γ(X.left, ⊤)).extendXIso e hk
  let iy := (Algebraic.Forms.algebraicDeRhamComplex Γ(Y.left, ⊤)).extendXIso e hk
  change (iy.hom ≫ p.f k ≫ ix.inv) ≫ ix.hom = iy.hom ≫ p.f k
  simp

def specGlobalAlgIso (B : Type) [CommRing B] [Algebra ℂ B] :
    CommAlgCat.of ℂ Γ((affineOver B).left, ⊤) ≅ CommAlgCat.of ℂ B where
  hom := CommAlgCat.ofHom (specGlobalAlgEquiv B).toAlgHom
  inv := CommAlgCat.ofHom (specGlobalAlgEquiv B).symm.toAlgHom
  hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext (specGlobalAlgEquiv B).symm_apply_apply)
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext (specGlobalAlgEquiv B).apply_symm_apply)

theorem specGlobalAlgEquiv_pullback {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℂ B] [Algebra ℂ C] (f : B →ₐ[ℂ] C)
    (a : Γ((affineOver B).left, ⊤)) :
    specGlobalAlgEquiv C (Algebraic.Sheaves.sectionPullback (affineOverMap f) ⊤ a) =
      f (specGlobalAlgEquiv B a) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom)) a

def specRawExteriorIso (B : Type) [CommRing B] [Algebra ℂ B] (k : ℕ) :
    RawSection (affineOver B) (k : ℤ) ≅ ModuleCat.of ℂ (Forms (CommAlgCat.of ℂ B) k) :=
  rawAffineDegreeIso (affineOver B) k ≪≫
    ((Algebraic.Forms.algebraicDeRhamFunctor ⋙ HomologicalComplex.eval _ _ k).mapIso
      (specGlobalAlgIso B)) ≪≫
    (Exterior.Forms.exteriorFormsEquiv B k).toModuleIso

def specLocalExteriorIso (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (k : ℕ) :
    FormSection (affineOver B) (k : ℤ) ≅ ModuleCat.of ℂ (Forms (CommAlgCat.of ℂ B) k) :=
  (localFormSectionIso B (complexStructure B) (k : ℤ)).symm ≪≫ specRawExteriorIso B k

theorem specRawExteriorIso_pullback {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℂ B] [Algebra ℂ C] (f : B →ₐ[ℂ] C) (k : ℕ) :
    rawSectionPullback (affineOverMap f) (k : ℤ) ≫ (specRawExteriorIso C k).hom =
      (specRawExteriorIso B k).hom ≫ ModuleCat.ofHom (formsMap (CommAlgCat.ofHom f) k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let s := Algebraic.Sheaves.sectionPullback (affineOverMap f) ⊤
  let b := (rawAffineDegreeIso (affineOver B) k).hom a
  have ha := ConcreteCategory.congr_hom (rawAffineDegreeIso_pullback (affineOverMap f) k) a
  change (rawAffineDegreeIso (affineOver C) k).hom (rawSectionPullback (affineOverMap f) k a) =
    Algebraic.Forms.pullback s k b at ha
  let eB := (specGlobalAlgEquiv B).toAlgHom
  let eC := (specGlobalAlgEquiv C).toAlgHom
  change Exterior.Forms.exteriorFormsEquiv C k (Algebraic.Forms.pullback eC k
    ((rawAffineDegreeIso (affineOver C) k).hom (rawSectionPullback (affineOverMap f) k a))) =
    formsMap (CommAlgCat.ofHom f) k
      (Exterior.Forms.exteriorFormsEquiv B k (Algebraic.Forms.pullback eB k b))
  rw [ha, ← Exterior.Forms.exteriorFormsEquiv_naturality]
  have h : eC.comp s = f.comp eB := AlgHom.ext (specGlobalAlgEquiv_pullback f)
  have hC := LinearMap.congr_fun (Algebraic.Forms.pullback_comp s eC k) b
  have hB := LinearMap.congr_fun (Algebraic.Forms.pullback_comp eB f k) b
  exact congrArg (Exterior.Forms.exteriorFormsEquiv C k)
    (hC.symm.trans ((congrArg (fun g => Algebraic.Forms.pullback g k b) h).trans hB))

theorem specLocalExteriorIso_pullback {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℂ B] [Algebra ℂ C] [IsLocalRing B] [IsLocalRing C]
    (f : B →ₐ[ℂ] C) (k : ℕ) :
    formSectionPullback (affineOverMap f) (k : ℤ) ≫ (specLocalExteriorIso C k).hom =
      (specLocalExteriorIso B k).hom ≫ ModuleCat.ofHom (formsMap (CommAlgCat.ofHom f) k) := by
  let eB := localFormSectionIso B (complexStructure B) (k : ℤ)
  let eC := localFormSectionIso C (complexStructure C) (k : ℤ)
  apply (cancel_epi eB.hom).mp
  have h := rawToFormSection_pullback (affineOverMap f) (k : ℤ)
  change eB.hom ≫ formSectionPullback (affineOverMap f) (k : ℤ) =
    rawSectionPullback (affineOverMap f) (k : ℤ) ≫ eC.hom at h
  change eB.hom ≫ formSectionPullback (affineOverMap f) (k : ℤ) ≫
    (eC.inv ≫ (specRawExteriorIso C k).hom) =
    eB.hom ≫ (eB.inv ≫ (specRawExteriorIso B k).hom) ≫
      ModuleCat.ofHom (formsMap (CommAlgCat.ofHom f) k)
  calc
    _ = rawSectionPullback (affineOverMap f) k ≫ (specRawExteriorIso C k).hom := by
      rw [← Category.assoc, h]
      simp
    _ = _ := by
      simpa only [Iso.hom_inv_id_assoc, Category.assoc] using specRawExteriorIso_pullback f k

#print axioms specLocalExteriorIso
#print axioms specLocalExteriorIso_pullback

end
end MumfordUpstream.AffineNativeForms
