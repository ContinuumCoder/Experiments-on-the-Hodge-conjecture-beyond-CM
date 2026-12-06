import MumfordUpstream.AlgebraicConormalModuleSheaf
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleEvaluation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorEquivalence
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSections

/-! The logarithmic obstruction as a morphism on the scheme's module
sheaves. The Cartier line and its dual place the conormal map in the
simple-pole and double-pole twists. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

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
    (OfModulesMonoidal.PresheafOfModules.sheafificationW
      (𝟙 X.ringCatSheaf.obj)).IsMonoidal := by
  change (OfModulesMonoidal.PresheafOfModules.sheafificationW
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsMonoidal
  infer_instance

private abbrev sheafify := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
private abbrev idealModule := SchemeIdealModule.BundleCycles.schemeIdealModule c

def conormalIdealPresheafIso : (idealModule Z c).val ≅ conormalIdealPresheaf Z c :=
  PresheafOfModules.isoMk
    (fun U => IdealModule.BundleCycles.schemeIdealModuleSectionsIso c U.unop)
    (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change ((IdealModule.BundleCycles.schemeIdealModuleSectionsIso c V.unop).hom
          ((idealModule Z c).val.map f s)).val =
        Z.left.presheaf.map f ((IdealModule.BundleCycles.schemeIdealModuleSectionsIso c U.unop).hom s).val
      rw [IdealModule.BundleCycles.schemeIdealModuleSectionsIso_apply,
        IdealModule.BundleCycles.schemeIdealModuleSectionsIso_apply]
      exact PresheafOfModules.naturality_apply
        (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c).val f s)

def conormalIdealSheafIso : idealModule Z c ≅ (sheafify Z).obj (conormalIdealPresheaf Z c) :=
  (Invertible.Scheme.Modules.sheafifyValIso (idealModule Z c)).symm ≪≫
    (sheafify Z).mapIso (conormalIdealPresheafIso Z c)

def conormalQuotientSheaf (q : ℕ) : Z.left.Modules :=
  (sheafify Z).obj (conormalQuotientPresheaf Z c q)

def conormalTensorSheafIso (q : ℕ) :
    idealModule Z c ⊗ exteriorModuleSheaf Z q ≅
      (sheafify Z).obj (conormalIdealPresheaf Z c ⊗ exteriorModulePresheaf Z q) :=
  (conormalIdealSheafIso Z c ⊗ᵢ Iso.refl (exteriorModuleSheaf Z q)) ≪≫
    Localization.Monoidal.μ (sheafify Z)
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 Z.left.ringCatSheaf.obj))
      (Iso.refl _) (conormalIdealPresheaf Z c) (exteriorModulePresheaf Z q)

def conormalWedgeSheaf (q : ℕ) :
    idealModule Z c ⊗ exteriorModuleSheaf Z q ⟶ conormalQuotientSheaf Z c (q+1) :=
  (conormalTensorSheafIso Z c q).hom ≫
    (sheafify Z).map (conormalWedgePresheaf Z c q)

/-- On a representative of a tensor of affine sections, the sheaf
map is the same conormal wedge as in the coordinate ring. -/
theorem conormalWedgeSheaf_unitTensor (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (a : conormalIdeal Z c U) (w : exteriorForms Z q U) :
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
    let T := conormalIdealPresheaf Z c ⊗ exteriorModulePresheaf Z q
    let t : T.obj U := TensorProduct.tmul (sectionRing Z U) a w
    (conormalWedgeSheaf Z c q).val.app U
        ((conormalTensorSheafIso Z c q).inv.val.app U ((adj.unit.app T).app U t)) =
      (adj.unit.app (conormalQuotientPresheaf Z c (q+1))).app U
        (Mumford.Cubic.idealQuotientLogWedge (conormalIdeal Z c U) q a w) := by
  dsimp only
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  let T := conormalIdealPresheaf Z c ⊗ exteriorModulePresheaf Z q
  let e := conormalTensorSheafIso Z c q
  let G := conormalWedgePresheaf Z c q
  let t : T.obj U := TensorProduct.tmul (sectionRing Z U) a w
  have h₁ : e.inv ≫ conormalWedgeSheaf Z c q = (sheafify Z).map G := by
    simp only [conormalWedgeSheaf, G, e, Iso.inv_hom_id_assoc]
  have h₁U := congrArg (fun k => k.val.app U ((adj.unit.app T).app U t)) h₁
  have h₂ := congrArg (fun k => k.app U t) (adj.unit.naturality G)
  exact h₁U.trans h₂.symm

/-- With a principal equation on the open, the sheaf obstruction on the
corresponding tensor of sections computes minus wedge by its differential
modulo that equation. -/
theorem conormalWedgeSheaf_unit_principalEquation (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : sectionRing Z U) (hU : conormalIdeal Z c U = Ideal.span {t})
    (a : conormalIdeal Z c U) (ha : a.val = t) (w : exteriorForms Z q U) :
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
    let T := conormalIdealPresheaf Z c ⊗ exteriorModulePresheaf Z q
    let s : T.obj U := TensorProduct.tmul (sectionRing Z U) a w
    let e := Submodule.quotEquivOfEq _ _ ((congrArg
      (fun I : Ideal (sectionRing Z U) => Mumford.Cubic.idealFormSubmodule ℂ I (q+1)) hU).trans
        (Mumford.Cubic.idealFormSubmodule_principal (K := ℂ) (q+1) t))
    (conormalWedgeSheaf Z c q).val.app U
        ((conormalTensorSheafIso Z c q).inv.val.app U ((adj.unit.app T).app U s)) =
      (adj.unit.app (conormalQuotientPresheaf Z c (q+1))).app U
        (e.symm (Mumford.Cubic.simplePoleDerivativeObstruction q t w)) := by
  dsimp only
  rw [conormalWedgeSheaf_unitTensor]
  apply congrArg
  let e := Submodule.quotEquivOfEq _ _ ((congrArg
    (fun I : Ideal (sectionRing Z U) => Mumford.Cubic.idealFormSubmodule ℂ I (q+1)) hU).trans
      (Mumford.Cubic.idealFormSubmodule_principal (K := ℂ) (q+1) t))
  apply e.injective
  change e (Mumford.Cubic.idealQuotientLogWedge _ q a w) =
    e (e.symm (Mumford.Cubic.simplePoleDerivativeObstruction q t w))
  rw [e.apply_symm_apply]
  exact Mumford.Cubic.idealQuotientLogWedge_of_principal _ q t hU a ha w

/-- The inverse Cartier ideal, the line bundle of forms with a permitted pole on E. -/
abbrev poleLine := Dual.Scheme.Modules.dualObj (idealModule Z c)

private def evaluationIso (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    idealModule Z c ⊗ poleLine Z c ≅ 𝟙_ Z.left.Modules :=
  TensorSections.monoidalTensorObjIso _ _ ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hI ≪≫
    (TensorSections.monoidalUnitObjIso _).symm

private def cartierLogDomainIso (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    exteriorModuleSheaf Z q ⊗ poleLine Z c ≅
      (idealModule Z c ⊗ exteriorModuleSheaf Z q) ⊗ (poleLine Z c ⊗ poleLine Z c) :=
  (λ_ (exteriorModuleSheaf Z q ⊗ poleLine Z c)).symm ≪≫
    ((evaluationIso Z c hI).symm ⊗ᵢ Iso.refl _) ≪≫
    α_ _ _ _ ≪≫
    (Iso.refl (idealModule Z c) ⊗ᵢ (α_ _ _ _).symm) ≪≫
    (Iso.refl (idealModule Z c) ⊗ᵢ
      (β_ (poleLine Z c) (exteriorModuleSheaf Z q) ⊗ᵢ Iso.refl _)) ≪≫
    (Iso.refl (idealModule Z c) ⊗ᵢ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The Cartier conormal obstruction on simple-pole forms. -/
def cartierLogObstruction (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    exteriorModuleSheaf Z q ⊗ poleLine Z c ⟶
      conormalQuotientSheaf Z c (q+1) ⊗ (poleLine Z c ⊗ poleLine Z c) :=
  (cartierLogDomainIso Z c q hI).hom ≫ (conormalWedgeSheaf Z c q ▷ _)

/-- The logarithmic forms are the kernel in the category of module sheaves. -/
def cartierLogModule (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) : Z.left.Modules :=
  kernel (cartierLogObstruction Z c q hI)

private def cancelTwistIso {P : Z.left.Modules} (e : P ≅ 𝟙_ Z.left.Modules)
    (M : Z.left.Modules) : M ⊗ P ≅ M := (Iso.refl M ⊗ᵢ e) ≪≫ (ρ_ M)

private theorem cancelTwistIso_naturality {P : Z.left.Modules} (e : P ≅ 𝟙_ Z.left.Modules)
    {M N : Z.left.Modules} (f : M ⟶ N) :
    (f ▷ P) ≫ (cancelTwistIso Z e N).hom = (cancelTwistIso Z e M).hom ≫ f := by
  change (f ▷ P) ≫ ((𝟙 N ⊗ₘ e.hom) ≫ (ρ_ N).hom) = ((𝟙 M ⊗ₘ e.hom) ≫ (ρ_ M).hom) ≫ f
  rw [← Category.assoc, Category.assoc (𝟙 M ⊗ₘ e.hom), ← rightUnitor_naturality,
    ← Category.assoc]
  congr 1
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- In a trivialization of the Cartier pole line the logarithmic module
is the associated sheaf of the presheaf conormal kernel. -/
def cartierLogModuleIsoSheafifiedKernel (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c))
    (e : poleLine Z c ≅ 𝟙_ Z.left.Modules) :
    cartierLogModule Z c q hI ≅ (sheafify Z).obj (kernel (conormalWedgePresheaf Z c q)) := by
  let e₂ := (e ⊗ᵢ e) ≪≫ (ρ_ (𝟙_ Z.left.Modules))
  let a := cartierLogDomainIso Z c q hI
  let F := conormalWedgeSheaf Z c q
  let S := cancelTwistIso Z e₂ (idealModule Z c ⊗ exteriorModuleSheaf Z q)
  let T := cancelTwistIso Z e₂ (conormalQuotientSheaf Z c (q+1))
  let i : cartierLogModule Z c q hI ≅ kernel F :=
    kernel.mapIso (cartierLogObstruction Z c q hI) F (a ≪≫ S) T (by
      change (a.hom ≫ (F ▷ _)) ≫ T.hom = (a.hom ≫ S.hom) ≫ F
      rw [Category.assoc, Category.assoc, cancelTwistIso_naturality])
  let j : kernel F ≅ kernel ((sheafify Z).map (conormalWedgePresheaf Z c q)) :=
    kernel.mapIso F _ (conormalTensorSheafIso Z c q) (Iso.refl _) (by
      simp only [conormalWedgeSheaf, F, Iso.refl_hom, Category.comp_id])
  exact i ≪≫ j ≪≫ (PreservesKernel.iso (sheafify Z) (conormalWedgePresheaf Z c q)).symm

private def squaredEvaluationIso
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    (idealModule Z c ⊗ idealModule Z c) ⊗ (poleLine Z c ⊗ poleLine Z c) ≅ 𝟙_ Z.left.Modules :=
  α_ _ _ _ ≪≫ (Iso.refl (idealModule Z c) ⊗ᵢ (α_ _ _ _).symm) ≪≫
    (Iso.refl (idealModule Z c) ⊗ᵢ (evaluationIso Z c hI ⊗ᵢ Iso.refl (poleLine Z c))) ≪≫
    (Iso.refl (idealModule Z c) ⊗ᵢ λ_ (poleLine Z c)) ≪≫ evaluationIso Z c hI

/-- The global logarithmic module is the associated sheaf of the
conormal kernel, with its intrinsic double-pole line twist retained. -/
def cartierLogModuleIsoTwistedSheafifiedKernel (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c)) :
    cartierLogModule Z c q hI ≅
      (sheafify Z).obj (kernel (conormalWedgePresheaf Z c q)) ⊗ (poleLine Z c ⊗ poleLine Z c) := by
  let P := poleLine Z c ⊗ poleLine Z c
  let Q := idealModule Z c ⊗ idealModule Z c
  let e := squaredEvaluationIso Z c hI
  let R := (InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse P Q
    (β_ P Q ≪≫ e) e).changeFunctor (BraidedCategory.tensorLeftIsoTensorRight P)
  let F := conormalWedgeSheaf Z c q
  let a := cartierLogDomainIso Z c q hI
  let i : cartierLogModule Z c q hI ≅ kernel (R.functor.map F) :=
    kernel.mapIso (cartierLogObstruction Z c q hI) _ a (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      rfl)
  let j : kernel F ≅ kernel ((sheafify Z).map (conormalWedgePresheaf Z c q)) :=
    kernel.mapIso F _ (conormalTensorSheafIso Z c q) (Iso.refl _) (by
      simp only [conormalWedgeSheaf, F, Iso.refl_hom, Category.comp_id])
  exact i ≪≫ (PreservesKernel.iso R.functor F).symm ≪≫
    R.functor.mapIso (j ≪≫ (PreservesKernel.iso (sheafify Z) (conormalWedgePresheaf Z c q)).symm)

#print axioms conormalIdealSheafIso
#print axioms conormalWedgeSheaf
#print axioms conormalWedgeSheaf_unitTensor
#print axioms conormalWedgeSheaf_unit_principalEquation
#print axioms cartierLogModule
#print axioms cartierLogModuleIsoSheafifiedKernel
#print axioms cartierLogModuleIsoTwistedSheafifiedKernel

/-- Cancelling a trivialized double-pole factor in the intrinsic
comparison recovers the untwisted comparison of kernels. -/
theorem cartierLogModuleIsoTwisted_cancel (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (idealModule Z c))
    (e : poleLine Z c ≅ 𝟙_ Z.left.Modules) :
    let e₂ := (e ⊗ᵢ e) ≪≫ (ρ_ (𝟙_ Z.left.Modules))
    let M := (sheafify Z).obj (kernel (conormalWedgePresheaf Z c q))
    (cartierLogModuleIsoTwistedSheafifiedKernel Z c q hI).hom ≫
      (((Iso.refl M) ⊗ᵢ e₂) ≪≫ (ρ_ M)).hom =
    (cartierLogModuleIsoSheafifiedKernel Z c q hI e).hom := by
  dsimp only
  let P := poleLine Z c ⊗ poleLine Z c
  let Q := idealModule Z c ⊗ idealModule Z c
  let F := conormalWedgeSheaf Z c q
  let w := conormalWedgePresheaf Z c q
  let M := (sheafify Z).obj (kernel w)
  let a := cartierLogDomainIso Z c q hI
  let e₂ := (e ⊗ᵢ e) ≪≫ (ρ_ (𝟙_ Z.left.Modules))
  let H := squaredEvaluationIso Z c hI
  let R := (InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse P Q (β_ P Q ≪≫ H) H).changeFunctor
    (BraidedCategory.tensorLeftIsoTensorRight P)
  let A := cartierLogModuleIsoTwistedSheafifiedKernel Z c q hI
  let B := cartierLogModuleIsoSheafifiedKernel Z c q hI e
  let i : cartierLogModule Z c q hI ≅ kernel (R.functor.map F) :=
    kernel.mapIso (cartierLogObstruction Z c q hI) _ a (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      rfl)
  let j : kernel F ≅ kernel ((sheafify Z).map w) :=
    kernel.mapIso F _ (conormalTensorSheafIso Z c q) (Iso.refl _) (by
      simp only [conormalWedgeSheaf, F, w, Iso.refl_hom, Category.comp_id])
  let S := cancelTwistIso Z e₂ (idealModule Z c ⊗ exteriorModuleSheaf Z q)
  let T := cancelTwistIso Z e₂ (conormalQuotientSheaf Z c (q+1))
  let k : cartierLogModule Z c q hI ≅ kernel F :=
    kernel.mapIso (cartierLogObstruction Z c q hI) F (a ≪≫ S) T (by
      change (a.hom ≫ (F ▷ _)) ≫ T.hom = (a.hom ≫ S.hom) ≫ F
      rw [Category.assoc, Category.assoc, cancelTwistIso_naturality])
  let d := PreservesKernel.iso (sheafify Z) w
  let f : M ⟶ idealModule Z c ⊗ exteriorModuleSheaf Z q :=
    (sheafify Z).map (kernel.ι w) ≫ (conormalTensorSheafIso Z c q).inv
  have hf : (j ≪≫ d.symm).hom ≫ f = kernel.ι F := by
    change (j.hom ≫ d.inv) ≫ (sheafify Z).map (kernel.ι w) ≫
      (conormalTensorSheafIso Z c q).inv = _
    rw [Category.assoc, ← Category.assoc d.inv, PreservesKernel.iso_inv_ι]
    have h : j.hom ≫ kernel.ι ((sheafify Z).map w) = kernel.ι F ≫ (conormalTensorSheafIso Z c q).hom := by
      simp [j]
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA : A.hom ≫ (f ▷ P) = kernel.ι (cartierLogObstruction Z c q hI) ≫ a.hom := by
    change ((i.hom ≫ (PreservesKernel.iso R.functor F).inv) ≫
      R.functor.map (j ≪≫ d.symm).hom) ≫ R.functor.map f = _
    rw [Category.assoc, ← R.functor.map_comp, hf, Category.assoc, PreservesKernel.iso_inv_ι]
    change i.hom ≫ kernel.ι (R.functor.map F) = _
    simp [i]
  have hB : B.hom ≫ f = kernel.ι (cartierLogObstruction Z c q hI) ≫ a.hom ≫ S.hom := by
    change (k.hom ≫ (j ≪≫ d.symm).hom) ≫ f = _
    rw [Category.assoc,hf]
    simp [k]
  have : Mono f := by dsimp only [f]; infer_instance
  apply (cancel_mono f).mp
  change (A.hom ≫ (cancelTwistIso Z e₂ M).hom) ≫ f = B.hom ≫ f
  rw [Category.assoc, ← cancelTwistIso_naturality Z e₂ f, ← Category.assoc, hA, hB, Category.assoc]

#print axioms cartierLogModuleIsoTwisted_cancel

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
