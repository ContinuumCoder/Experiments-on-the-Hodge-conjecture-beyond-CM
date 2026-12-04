import OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.CochainPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleForgetNormalization

/-! Local normalization of the original algebraic one-form pullback. -/

namespace MumfordUpstream.AlgebraicOneFormPullback

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X Y : Over ProjectiveSpace.complexBase}

private abbrev S (V : Over ProjectiveSpace.complexBase) :=
  (Algebraic.Sheaves.algebraicDeRhamSheafComplex V).X 1

private abbrev P (V : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.formPresheaf V 1

/-- Application of the original sheaf-complex pullback to an actual
algebraic one-form on the indicated open. -/
def pullback (f : X ⟶ Y) (U : Y.left.Opens) :
    (S Y).obj.obj (op U) ⟶ (S X).obj.obj (op (f.left ⁻¹ᵁ U)) :=
  ((Sheaf.CochainPullback.deRhamSheafDirectImage f).f 1).hom.app (op U)

private def formUnit (V : Over ProjectiveSpace.complexBase) :=
  toSheafify (Opens.grothendieckTopology V.left) (P V)

/-- Sheaf pullback of a raw regular algebraic differential is the
sheafified raw pullback along the actual regular-function map. -/
theorem pullback_raw (f : X ⟶ Y) (U : Y.left.Opens) (a : (P Y).obj (op U)) :
    pullback f U ((formUnit Y).app (op U) a) =
      (formUnit X).app (op (f.left ⁻¹ᵁ U))
        (Algebraic.Forms.pullback (Algebraic.Sheaves.sectionPullback f U) 1 a) := by
  let adj := Sheaf.CochainPullback.sheafificationComplexAdjunction Y
  let Q := Algebraic.Sheaves.deRhamPresheafComplex Y
  let g := Sheaf.CochainPullback.deRhamSheafDirectImage f
  let G := (sheafToPresheaf (Opens.grothendieckTopology Y.left) (ModuleCat.{0} ℂ)).mapHomologicalComplex
    (ComplexShape.up ℕ)
  have h : adj.unit.app Q ≫ G.map g =
      Sheaf.CochainPullback.presheafToDirectImageSheafComplex f :=
    (adj.homEquiv_unit Q _ g).symm.trans
      ((adj.homEquiv Q _).apply_symm_apply _)
  exact congrArg (fun k => (k.f 1).app (op U) a) h

/-- The original algebraic one-form section determined by an exterior
differential before sheafification. -/
def rawExteriorSection (V : Over ProjectiveSpace.complexBase) (U : V.left.Opens)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf V 1).obj (op U)) :
    (S V).obj.obj (op U) :=
  (formUnit V).app (op U) ((Exterior.Forms.exteriorFormPresheafIso V 1).inv.app (op U) a)

/-- Reading a native exterior section in the algebraic de Rham complex
agrees with the original algebraic representative on a raw section. -/
theorem rawExteriorSection_eq (V : Over ProjectiveSpace.complexBase) (U : V.left.Opens)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf V 1).obj (op U)) :
    (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso V 1).hom.hom.app (op U)
        (((PresheafOfModules.sheafificationAdjunction.{0} (R := V.left.ringCatSheaf)
          (𝟙 V.left.ringCatSheaf.obj)).unit.app
            (Exterior.ModuleSheaf.exteriorFormsModulePresheaf V 1)).app (op U) a) =
      rawExteriorSection V U a := by
  exact congrArg (fun k => k.app (op U) a)
    (Exterior.ModuleForgetNormalization.exteriorFormsModuleSheafForgetIso_unit V 1)

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

/-- The original form presheaf and its sheafification are complex-linear. -/
def rawExteriorSectionLinear (V : Over ProjectiveSpace.complexBase) (U : V.left.Opens) :
    (formsPresheaf ℂ V 1).obj (op U) →ₗ[ℂ] (S V).obj.obj (op U) :=
  ((formUnit V).app (op U)).hom.comp ((Exterior.Forms.exteriorFormPresheafIso V 1).inv.app (op U)).hom

theorem rawExteriorSectionLinear_apply (V : Over ProjectiveSpace.complexBase) (U : V.left.Opens)
    (a : (formsPresheaf ℂ V 1).obj (op U)) :
    rawExteriorSectionLinear V U a = rawExteriorSection V U a := rfl

/-- On the literal exterior differential the original algebraic pullback
is exterior functoriality of the same regular-function map. -/
theorem pullback_rawExteriorSection (f : X ⟶ Y) (U : Y.left.Opens)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf Y 1).obj (op U)) :
    pullback f U (rawExteriorSection Y U a) =
      rawExteriorSection X (f.left ⁻¹ᵁ U)
        (formsMap (CommAlgCat.ofHom (Algebraic.Sheaves.sectionPullback f U)) 1 a) := by
  unfold rawExteriorSection
  rw [pullback_raw]
  let V := f.left ⁻¹ᵁ U
  let eX := Exterior.Forms.exteriorFormPresheafIso X 1
  let eY := Exterior.Forms.exteriorFormPresheafIso Y 1
  let φ := Algebraic.Sheaves.sectionPullback f U
  let c : (formsPresheaf ℂ Y 1).obj (op U) := a
  have hY : eY.hom.app (op U) (eY.inv.app (op U) c) = c :=
    ConcreteCategory.congr_hom (congrArg (fun q => q.app (op U)) eY.inv_hom_id) c
  let d : (formsPresheaf ℂ X 1).obj (op V) := formsMap (CommAlgCat.ofHom φ) 1 a
  have hX : eX.hom.app (op V) (eX.inv.app (op V) d) = d :=
    ConcreteCategory.congr_hom (congrArg (fun q => q.app (op V)) eX.inv_hom_id) d
  have h : eX.hom.app (op V) (Algebraic.Forms.pullback φ 1 (eY.inv.app (op U) c)) = d :=
    (Exterior.Forms.exteriorFormsEquiv_naturality _ φ 1 (eY.inv.app (op U) c)).trans
      (congrArg (formsMap (CommAlgCat.ofHom φ) 1) hY)
  exact congrArg (fun k => (formUnit X).app (op V) k)
    ((ConcreteCategory.bijective_of_isIso (eX.hom.app (op V))).injective (h.trans hX.symm))

/-- Pullback on sections of the original sheaf of structure-module
differentials, expressed through the pinned comparison of form sheaves. -/
def exteriorPullback (f : X ⟶ Y) (U : Y.left.Opens)
    (s : Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf Y 1, U)) :
    Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1, f.left ⁻¹ᵁ U) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1).inv.hom.app (op (f.left ⁻¹ᵁ U))
    (pullback f U ((Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Y 1).hom.hom.app (op U) s))

theorem exteriorPullback_restrict (f : X ⟶ Y) {U W : Y.left.Opens} (i : W ⟶ U)
    (s : Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf Y 1, U)) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1).presheaf.map
        ((Opens.map f.left.base).map i).op (exteriorPullback f U s) =
      exteriorPullback f W ((Exterior.ModuleSheaf.exteriorFormsModuleSheaf Y 1).presheaf.map i.op s) := by
  let eX := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  let eY := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Y 1
  let j := ((Opens.map f.left.base).map i).op
  let ψ := (Sheaf.CochainPullback.deRhamSheafDirectImage f).f 1
  have hX (a : (S X).obj.obj (op (f.left ⁻¹ᵁ U))) :
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1).presheaf.map j
        (eX.inv.hom.app (op (f.left ⁻¹ᵁ U)) a) =
        eX.inv.hom.app (op (f.left ⁻¹ᵁ W)) ((S X).obj.map j a) :=
    (ConcreteCategory.congr_hom (eX.inv.hom.naturality j) a).symm
  have hY : eY.hom.hom.app (op W)
      ((Exterior.ModuleSheaf.exteriorFormsModuleSheaf Y 1).presheaf.map i.op s) =
        (S Y).obj.map i.op (eY.hom.hom.app (op U) s) :=
    ConcreteCategory.congr_hom (eY.hom.hom.naturality i.op) s
  have hg (a : (S Y).obj.obj (op U)) : (S X).obj.map j (pullback f U a) =
      pullback f W ((S Y).obj.map i.op a) :=
    (ConcreteCategory.congr_hom (ψ.hom.naturality i.op) a).symm
  change (Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1).presheaf.map j
      (eX.inv.hom.app (op (f.left ⁻¹ᵁ U)) (pullback f U (eY.hom.hom.app (op U) s))) =
    eX.inv.hom.app (op (f.left ⁻¹ᵁ W)) (pullback f W (eY.hom.hom.app (op W)
      ((Exterior.ModuleSheaf.exteriorFormsModuleSheaf Y 1).presheaf.map i.op s)))
  rw [hX, hg, hY]

/-- The normalization of native pullback on a representative before sheafification. -/
theorem exteriorPullback_raw (f : X ⟶ Y) (U : Y.left.Opens)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf Y 1).obj (op U)) :
    let N := fun (V : Over ProjectiveSpace.complexBase) (T : V.left.Opens) =>
      ((PresheafOfModules.sheafificationAdjunction.{0} (R := V.left.ringCatSheaf)
        (𝟙 V.left.ringCatSheaf.obj)).unit.app (Exterior.ModuleSheaf.exteriorFormsModulePresheaf V 1)).app (op T)
    exteriorPullback f U (N Y U a) =
      N X (f.left ⁻¹ᵁ U) (formsMap (CommAlgCat.ofHom (Algebraic.Sheaves.sectionPullback f U)) 1 a) := by
  dsimp only
  unfold exteriorPullback
  rw [rawExteriorSection_eq, pullback_rawExteriorSection, ← rawExteriorSection_eq]
  let e := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  let W := f.left ⁻¹ᵁ U
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op W)) e.hom_inv_id) _

#print axioms pullback_raw
#print axioms rawExteriorSection_eq
#print axioms pullback_rawExteriorSection
#print axioms exteriorPullback_restrict
#print axioms exteriorPullback_raw

end

end MumfordUpstream.AlgebraicOneFormPullback
