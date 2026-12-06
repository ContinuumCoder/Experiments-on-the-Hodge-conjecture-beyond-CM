import MumfordUpstream.AlgebraicConormalKernelSections
import MumfordUpstream.CartierLogTwistedSections
import MumfordUpstream.CartierIdealDualFrame
import MumfordUpstream.LocalTensorSectionBraiding
import Mumford.CubicLogInclusionDifferential

/-! Including ordinary forms in the logarithmic sheaf can be done
intrinsically, by multiplying its native conormal numerator by the
Cartier ideal and cancelling the two pole-line factors. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory BraidedCategory
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.LocalTensorSectionBraiding
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local instance regularLogInclusionScalar (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

private abbrev I := conormalIdealPresheaf Z c
private abbrev F (q : ℕ) := exteriorModulePresheaf Z q
private abbrev T (q : ℕ) := PresheafOfModulesOfCommRing.Monoidal.tensorObj (I Z c) (F Z q)
private abbrev P (q : ℕ) := PresheafOfModulesOfCommRing.Monoidal.tensorObj (I Z c) (T Z c q)

private def regularNumeratorTensor (q : ℕ) (U : Z.left.Opensᵒᵖ) : (P Z c q).obj U ⟶ (T Z c q).obj U :=
  ModuleCat.ofHom (TensorProduct.lift {
    toFun a := LinearMap.lsmul (sectionRing Z U) ((T Z c q).obj U) a.val
    map_add' a b := by ext v; exact add_smul a.val b.val v
    map_smul' a b := by ext v; exact mul_smul a b.val v })

private def regularNumeratorPresheaf (q : ℕ) : P Z c q ⟶ T Z c q where
  app U := regularNumeratorTensor Z c q U
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := (I Z c).obj U) (M₂ := (T Z c q).obj U)
    intro a w
    change conormalIdeal Z c U at a
    have h := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := I Z c) (M₂ := T Z c q) f a w
    change regularNumeratorTensor Z c q V ((P Z c q).map f (a ⊗ₜ[sectionRing Z U] w)) =
      (T Z c q).map f (a.val • w)
    refine (congrArg (regularNumeratorTensor Z c q V) h).trans ?_
    change sectionRestriction Z f a.val • (T Z c q).map f w = (T Z c q).map f (a.val • w)
    exact (map_smul ((T Z c q).map f).hom a.val w).symm

private theorem regularNumeratorPresheaf_zero (q : ℕ) :
    regularNumeratorPresheaf Z c q ≫ conormalWedgePresheaf Z c q = 0 := by
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := (I Z c).obj U) (M₂ := (T Z c q).obj U)
  intro a w
  change conormalIdeal Z c U at a
  change (conormalWedgePresheaf Z c q).app U (a.val • w) = 0
  rw [map_smul]
  obtain ⟨v,hv⟩ := (idealFormSubmodule ℂ (conormalIdeal Z c U) (q+1)).mkQ_surjective
    ((conormalWedgePresheaf Z c q).app U w)
  let m := (idealFormSubmodule ℂ (conormalIdeal Z c U) (q+1)).mkQ
  calc
    _ = a.val • m v := congrArg (fun x : idealFormQuotient ℂ (conormalIdeal Z c U) (q+1) => a.val • x) hv.symm
    _ = m (a.val • v) := (map_smul m a.val v).symm
    _ = 0 := quotientIdealForm_smul (conormalIdeal Z c U) (q+1) a v

/-- Before cancelling the pole line, ordinary exterior forms enter the
native presheaf kernel by multiplication by the Cartier ideal. -/
def regularToConormalKernel (q : ℕ) : P Z c q ⟶ kernel (conormalWedgePresheaf Z c q) :=
  kernel.lift _ (regularNumeratorPresheaf Z c q) (regularNumeratorPresheaf_zero Z c q)

theorem regularToConormalKernel_tensor (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (a b : conormalIdeal Z c U) (w : exteriorForms Z q U) :
    (kernel.ι (conormalWedgePresheaf Z c q)).app U
      ((regularToConormalKernel Z c q).app U (a ⊗ₜ[sectionRing Z U] (b ⊗ₜ[sectionRing Z U] w))) =
      b ⊗ₜ[sectionRing Z U] (a.val • w) := by
  have h := congrArg (fun f : P Z c q ⟶ T Z c q => f.app U
    (a ⊗ₜ[sectionRing Z U] (b ⊗ₜ[sectionRing Z U] w)))
    (kernel.lift_ι (conormalWedgePresheaf Z c q) (regularNumeratorPresheaf Z c q) (regularNumeratorPresheaf_zero Z c q))
  change _ = (regularNumeratorPresheaf Z c q).app U (a ⊗ₜ[sectionRing Z U] (b ⊗ₜ[sectionRing Z U] w)) at h
  refine h.trans ?_
  change a.val • (b ⊗ₜ[sectionRing Z U] w) = _
  exact (TensorProduct.tmul_smul _ _ _).symm

theorem regularToConormalKernel_principal (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : sectionRing Z U) (hI : conormalIdeal Z c U = Ideal.span {t})
    (ht : IsRegular t) (w : exteriorForms Z q U) :
    let a := chosenPrincipalGenerator (conormalIdeal Z c U) t hI
    (regularToConormalKernel Z c q).app U (a ⊗ₜ[sectionRing Z U] (a ⊗ₜ[sectionRing Z U] w)) =
      conormalKernelSectionEquiv Z c q U t hI ht (regularLogNumerator q t w) := by
  intro a
  apply conormalPresheafKernel_inclusion_injective Z c q U
  rw [regularToConormalKernel_tensor, conormalKernelSectionEquiv_inclusion, principalConormalTensorFrame_apply]
  rfl

section Modules

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

local instance (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) := by
  change MonoidalCategory X.Modules
  exact Monoidal.Scheme.Modules.monoidalCategory X

local instance (X : Scheme.{0}) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).IsLocalization
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)) := by
  change (PresheafOfModules.sheafification
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsLocalization
    (OfModulesMonoidal.PresheafOfModules.sheafificationW
      (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
        X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj))
  infer_instance

local instance (X : Scheme.{0}) :
    (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)).IsMonoidal := by
  change (OfModulesMonoidal.PresheafOfModules.sheafificationW
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsMonoidal
  infer_instance

private abbrev sheafify := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
private abbrev idealModule := SchemeIdealModule.BundleCycles.schemeIdealModule c

private def evaluatePair (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    idealModule Z c ⊗ poleLine Z c ≅ 𝟙_ Z.left.Modules :=
  TensorSections.monoidalTensorObjIso _ _ ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hI ≪≫
    (TensorSections.monoidalUnitObjIso _).symm

private def regularNumeratorFrame (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    exteriorModuleSheaf Z q ≅ (idealModule Z c ⊗ (idealModule Z c ⊗ exteriorModuleSheaf Z q)) ⊗
      (poleLine Z c ⊗ poleLine Z c) := by
  let A := idealModule Z c
  let U := poleLine Z c
  let C := exteriorModuleSheaf Z q
  let e : (A ⊗ A) ⊗ (U ⊗ U) ≅ 𝟙_ Z.left.Modules :=
    α_ _ _ _ ≪≫ (Iso.refl A ⊗ᵢ (α_ _ _ _).symm) ≪≫
      (Iso.refl A ⊗ᵢ (evaluatePair Z c hI ⊗ᵢ Iso.refl U)) ≪≫
      (Iso.refl A ⊗ᵢ λ_ U) ≪≫ evaluatePair Z c hI
  exact (λ_ C).symm ≪≫ (e.symm ⊗ᵢ Iso.refl C) ≪≫ α_ _ _ _ ≪≫
    (Iso.refl (A ⊗ A) ⊗ᵢ β_ (U ⊗ U) C) ≪≫ (α_ _ _ _).symm ≪≫
    (α_ A A C ⊗ᵢ Iso.refl (U ⊗ U))

private def regularNumeratorSheafIso (q : ℕ) :
    idealModule Z c ⊗ (idealModule Z c ⊗ exteriorModuleSheaf Z q) ≅ (sheafify Z).obj (P Z c q) :=
  (conormalIdealSheafIso Z c ⊗ᵢ conormalTensorSheafIso Z c q) ≪≫
    Localization.Monoidal.μ (sheafify Z)
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 Z.left.ringCatSheaf.obj))
      (Iso.refl _) (I Z c) (T Z c q)

private theorem sheafComp_apply {X : Scheme.{0}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (U : X.Opens) (s : Γ(M,U)) : (f ≫ g).val.app (op U) s =
      g.val.app (op U) (f.val.app (op U) s) := rfl

private theorem sheafId_apply {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    (show M ⟶ M from 𝟙 M).val.app (op U) s = s := rfl

/-- The global map from the actual algebraic exterior sheaf into the
Cartier log sheaf, obtained from the intrinsic conormal numerator. -/
def regularToCartierLogModule (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    exteriorModuleSheaf Z q ⟶ cartierLogModule Z c q hI :=
  (regularNumeratorFrame Z c q hI).hom ≫
    (((regularNumeratorSheafIso Z c q).hom ≫ (sheafify Z).map (regularToConormalKernel Z c q)) ▷
      (poleLine Z c ⊗ poleLine Z c)) ≫
    (cartierLogModuleIsoTwistedSheafifiedKernel Z c q hI).inv

private theorem evaluatePair_normalized (U : Z.left.Opens)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c))
    (a : Γ(idealModule Z c,U)) (p : Γ(poleLine Z c,U))
    (hp : Evaluation.SheafOfModules.evalSection Z.left.ringCatSheaf (idealModule Z c) U p a = 1) :
    (evaluatePair Z c hI).hom.val.app (op U)
      (TensorSections.tensorSection (idealModule Z c) (poleLine Z c) U a p) =
      PowerCancellationPairing.localMonoidalUnitSection Z.left U := by
  let E := evaluatePair Z c hI
  let e := TensorSections.monoidalUnitObjIso Z.left
  let x := TensorSections.tensorSection (idealModule Z c) (poleLine Z c) U a p
  let ev := SheafOfModules.evaluation.{0} Z.left.ringCatSheaf (op U)
  apply (ev.mapIso e).toLinearEquiv.injective
  have h := congrArg (fun f => f.val.app (op U) x)
    (InvertibleCancellationPairing.invertibleCancellationPairing_hom (idealModule Z c) hI)
  change e.hom.val.app (op U) (E.hom.val.app (op U) x) =
    (TensorFrameSections.dualPairing (idealModule Z c)).val.app (op U) x at h
  have h' := (TensorFrameSections.dualPairing_tensorSection (idealModule Z c) U a p).trans hp
  exact h.trans (h'.trans (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e (op U)
    (1 : Γ(Z.left,U))).symm)

private theorem regularNumeratorFrame_apply (q : ℕ) (U : Z.left.Opens)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c))
    (a : Γ(idealModule Z c,U)) (p : Γ(poleLine Z c,U))
    (hp : Evaluation.SheafOfModules.evalSection Z.left.ringCatSheaf (idealModule Z c) U p a = 1)
    (w : Γ(exteriorModuleSheaf Z q,U)) :
    (regularNumeratorFrame Z c q hI).hom.val.app (op U) w =
      TensorSections.tensorSection _ _ U
        (TensorSections.tensorSection _ _ U a (TensorSections.tensorSection _ _ U a w))
        (TensorSections.tensorSection _ _ U p p) := by
  let I := idealModule Z c
  let P := poleLine Z c
  let F := exteriorModuleSheaf Z q
  let e := evaluatePair Z c hI
  let e₂ : (I ⊗ I) ⊗ (P ⊗ P) ≅ 𝟙_ Z.left.Modules :=
    α_ _ _ _ ≪≫ (Iso.refl I ⊗ᵢ (α_ _ _ _).symm) ≪≫
      (Iso.refl I ⊗ᵢ (e ⊗ᵢ Iso.refl P)) ≪≫ (Iso.refl I ⊗ᵢ λ_ P) ≪≫ e
  let u := PowerCancellationPairing.localMonoidalUnitSection Z.left U
  let aa := TensorSections.tensorSection I I U a a
  let pp := TensorSections.tensorSection P P U p p
  let v := TensorSections.tensorSection (I ⊗ I) (P ⊗ P) U aa pp
  have he : e.hom.val.app (op U) (TensorSections.tensorSection I P U a p) = u :=
    evaluatePair_normalized Z c U hI a p hp
  have hLeftP : (λ_ P).hom.val.app (op U)
      (TensorSections.tensorSection (𝟙_ Z.left.Modules) P U u p) = p := leftUnitor_tensorSection P U p
  have h2 : e₂.hom.val.app (op U) v = u := by
    dsimp only [e₂,v,aa,pp]
    simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      sheafComp_apply (X := Z.left),
      LocalTensorSectionCoherence.associator_tensorSection,
      LocalTensorSectionCoherence.associator_inv_tensorSection,
      TensorFrameSections.tensorSection_map, sheafId_apply (X := Z.left)]
    have hv := (congrArg (fun t => (λ_ P).hom.val.app (op U)
      (TensorSections.tensorSection (𝟙_ Z.left.Modules) P U t p)) he).trans hLeftP
    exact (congrArg (fun p' => e.hom.val.app (op U) (TensorSections.tensorSection I P U a p')) hv).trans he
  have h2i : e₂.inv.val.app (op U) u = v := by
    exact (congrArg (e₂.inv.val.app (op U)) h2).symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e₂.symm (op U) v)
  have hl : (λ_ F).inv.val.app (op U) w = TensorSections.tensorSection (𝟙_ Z.left.Modules) F U u w := by
    have hh := leftUnitor_tensorSection F U w
    exact (congrArg ((λ_ F).inv.val.app (op U)) hh).symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT (λ_ F).symm (op U) _)
  change (((λ_ F).symm ≪≫ (e₂.symm ⊗ᵢ Iso.refl F) ≪≫ α_ _ _ _ ≪≫
      (Iso.refl (I ⊗ I) ⊗ᵢ β_ (P ⊗ P) F) ≪≫ (α_ _ _ _).symm ≪≫
      (α_ I I F ⊗ᵢ Iso.refl (P ⊗ P))).hom).val.app (op U) w = _
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    sheafComp_apply (X := Z.left),
    hl, TensorFrameSections.tensorSection_map, sheafId_apply (X := Z.left), h2i,
    v, aa, pp, LocalTensorSectionCoherence.associator_tensorSection,
    LocalTensorSectionCoherence.associator_inv_tensorSection, braiding_tensorSection]
  rfl

#print axioms regularNumeratorFrame_apply

theorem sheafification_tensorUnitSections (A B : Z.left.PresheafOfModules) (U : Z.left.Opens)
    (a : A.obj (op U)) (b : B.obj (op U)) :
    let L := sheafify Z
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
    (Localization.Monoidal.μ L
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 Z.left.ringCatSheaf.obj))
      (Iso.refl _) A B).hom.val.app (op U)
      (TensorSections.tensorSection (L.obj A) (L.obj B) U
        ((adj.unit.app A).app (op U) a) ((adj.unit.app B).app (op U) b)) =
      (adj.unit.app (A ⊗ B)).app (op U) (a ⊗ₜ b) := by
  dsimp only
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  let e := Localization.Monoidal.μ (sheafify Z)
    (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 Z.left.ringCatSheaf.obj))
    (Iso.refl _) A B
  have h := SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e (op U)
    ((adj.unit.app (A ⊗ B)).app (op U) (a ⊗ₜ b))
  have hk := TensorSections.sheafification_δ_unit_tmul_eq_tensorSection A B U a b
  change e.inv.val.app (op U) ((adj.unit.app (A ⊗ B)).app (op U) (a ⊗ₜ b)) = _ at hk
  exact (congrArg (e.hom.val.app (op U)) hk).symm.trans h

theorem conormalIdealSheafIso_affineOpenGenerator [QuasiCompact c] (U : Z.left.affineOpens)
    (t : sectionRing Z (op U.1)) (hT : conormalIdeal Z c (op U.1) = Ideal.span {t}) :
    let a := affineOpenPrincipalIdealSection c U t hT
    let b := chosenPrincipalGenerator (conormalIdeal Z c (op U.1)) t hT
    (conormalIdealSheafIso Z c).hom.val.app (op U.1) a =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app (I Z c)).app (op U.1) b := by
  intro a b
  let V := U.1
  let L := sheafify Z
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  have ha₀ : (conormalIdealPresheafIso Z c).hom.app (op V) a = b := by
    apply Subtype.ext
    rw [show ((conormalIdealPresheafIso Z c).hom.app (op V) a).val =
      (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c).app V a from
        IdealModule.BundleCycles.schemeIdealModuleSectionsIso_apply c V a]
    exact affineOpenPrincipalIdealSection_image c U t hT
  let e₀ := Invertible.Scheme.Modules.sheafifyValIso (idealModule Z c)
  have h₀ : e₀.inv.val.app (op V) a = (adj.unit.app (idealModule Z c).val).app (op V) a := by
    let ev := SheafOfModules.evaluation.{0} Z.left.ringCatSheaf (op V)
    apply (ev.mapIso e₀).toLinearEquiv.injective
    exact (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e₀ (op V) a).trans
      (TensorFrameSections.sheafifyValIso_hom_unit_apply (idealModule Z c) V a).symm
  change (L.map (conormalIdealPresheafIso Z c).hom).val.app (op V) (e₀.inv.val.app (op V) a) = _
  have h := congrArg (fun f => f.app (op V) a) (adj.unit.naturality (conormalIdealPresheafIso Z c).hom)
  exact (congrArg ((L.map (conormalIdealPresheafIso Z c).hom).val.app (op V)) h₀).trans
    (h.symm.trans (congrArg ((adj.unit.app (I Z c)).app (op V)) ha₀))

theorem regularToCartierLogModule_affineNumerator [QuasiCompact c] (q : ℕ) (U : Z.left.affineOpens)
    (t : sectionRing Z (op U.1)) (hT : conormalIdeal Z c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c))
    (w : exteriorForms Z q (op U.1)) :
    (regularToCartierLogModule Z c q hI).val.app (op U.1)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app (F Z q)).app
        (op U.1) w) =
    cartierLogTwistedSection Z c q (op U.1) t hT ht hI
      (affineCartierNormalizedDual c U t hT ht) (regularLogNumerator q t w) := by
  let V := U.1
  let L := sheafify Z
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  let p : Γ(poleLine Z c,V) := affineCartierNormalizedDual c U t hT ht
  let a : Γ(idealModule Z c,V) := affineOpenPrincipalIdealSection c U t hT
  let b := chosenPrincipalGenerator (conormalIdeal Z c (op V)) t hT
  let wS : Γ(exteriorModuleSheaf Z q,V) := (adj.unit.app (F Z q)).app (op V) w
  have hp : Evaluation.SheafOfModules.evalSection Z.left.ringCatSheaf (idealModule Z c) V p a = 1 :=
    affineCartierNormalizedDual_evaluation c U t hT ht
  have ha : (conormalIdealSheafIso Z c).hom.val.app (op V) a = (adj.unit.app (I Z c)).app (op V) b := by
    exact conormalIdealSheafIso_affineOpenGenerator Z c U t hT
  let T_I := TensorSections.tensorSection (idealModule Z c) (exteriorModuleSheaf Z q) V a wS
  have hT_I : (conormalTensorSheafIso Z c q).hom.val.app (op V) T_I =
      (adj.unit.app (T Z c q)).app (op V) (b ⊗ₜ w) := by
    dsimp only [T_I,conormalTensorSheafIso]
    simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, sheafComp_apply (X := Z.left),
      TensorFrameSections.tensorSection_map, sheafId_apply (X := Z.left), ha]
    exact sheafification_tensorUnitSections Z (I Z c) (F Z q) V b w
  let aaw := TensorSections.tensorSection (idealModule Z c) (idealModule Z c ⊗ exteriorModuleSheaf Z q) V a T_I
  have hP : (regularNumeratorSheafIso Z c q).hom.val.app (op V) aaw =
      (adj.unit.app (P Z c q)).app (op V) (b ⊗ₜ (show (T Z c q).obj (op V) from b ⊗ₜ w)) := by
    dsimp only [aaw,regularNumeratorSheafIso]
    simp only [Iso.trans_hom, tensorIso_hom, sheafComp_apply (X := Z.left),
      TensorFrameSections.tensorSection_map, ha, hT_I]
    exact sheafification_tensorUnitSections Z (I Z c) (T Z c q) V b (show (T Z c q).obj (op V) from b ⊗ₜ w)
  let r := regularToConormalKernel Z c q
  have hR : (L.map r).val.app (op V) ((regularNumeratorSheafIso Z c q).hom.val.app (op V) aaw) =
      (adj.unit.app (kernel (conormalWedgePresheaf Z c q))).app (op V)
        (conormalKernelSectionEquiv Z c q (op V) t hT ht (regularLogNumerator q t w)) := by
    rw [hP]
    have hn := congrArg (fun f => f.app (op V) (b ⊗ₜ (show (T Z c q).obj (op V) from b ⊗ₜ w)))
      (adj.unit.naturality r)
    exact hn.symm.trans (congrArg ((adj.unit.app (kernel (conormalWedgePresheaf Z c q))).app (op V))
      (regularToConormalKernel_principal Z c q (op V) t hT ht w))
  have hFrame := regularNumeratorFrame_apply Z c q V hI a p hp wS
  unfold regularToCartierLogModule cartierLogTwistedSection
  dsimp only
  simp only [sheafComp_apply (X := Z.left)]
  change (cartierLogModuleIsoTwistedSheafifiedKernel Z c q hI).inv.val.app (op V) _ = _
  apply congrArg ((cartierLogModuleIsoTwistedSheafifiedKernel Z c q hI).inv.val.app (op V))
  rw [show (((regularNumeratorFrame Z c q hI).hom).val.app (op V) wS) =
    TensorSections.tensorSection _ _ V aaw (TensorSections.tensorSection (poleLine Z c) (poleLine Z c) V p p) from hFrame]
  rw [← tensorHom_id, TensorFrameSections.tensorSection_map]
  simp only [sheafComp_apply (X := Z.left), sheafId_apply (X := Z.left)]
  let K : Z.left.Modules := (sheafify Z).obj (kernel (conormalWedgePresheaf Z c q))
  let P₀ := poleLine Z c
  exact congrArg (fun s => TensorSections.tensorSection K (P₀ ⊗ P₀) V s
      (TensorSections.tensorSection P₀ P₀ V p p)) hR

#print axioms regularToCartierLogModule_affineNumerator

end Modules

#print axioms regularToConormalKernel
#print axioms regularToConormalKernel_tensor
#print axioms regularToConormalKernel_principal
#print axioms regularToCartierLogModule

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
