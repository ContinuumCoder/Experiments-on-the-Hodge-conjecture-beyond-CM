import MumfordUpstream.ConormalPullbackCoefficients
import MumfordUpstream.CubicConormalTensorMap
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-! The native conormal obstruction commutes with the map of
presheaves induced by a morphism of schemes with boundary. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

variable {X Y : Over complexBase} {E E' : Scheme.{0}}
  (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
  (h : g ≫ c = d ≫ f.left)

attribute [local instance] sectionAlgebra

private abbrev F := Opens.map f.left.base
private abbrev P := PresheafOfModules.pushforward
  (F := F f) f.left.toRingCatSheafHom.hom
private abbrev T {Z : Over complexBase} {C : Scheme.{0}} (i : C ⟶ Z.left) (q : ℕ) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (conormalIdealPresheaf Z i) (exteriorModulePresheaf Z q)
private abbrev Q {Z : Over complexBase} {C : Scheme.{0}} (i : C ⟶ Z.left) (q : ℕ) :=
  conormalQuotientPresheaf Z i q

private theorem exteriorPullback_restriction {U V : Y.left.Opensᵒᵖ} (r : U ⟶ V)
    (q : ℕ) (w : exteriorForms Y q U) :
    formsMap (CommAlgCat.ofHom (sectionPullback f V.unop)) q (sectionCoefficientExterior Y r q w) =
      sectionCoefficientExterior X ((F f).op.map r) q
        (formsMap (CommAlgCat.ofHom (sectionPullback f U.unop)) q w) := by
  let s := (F f).op.map r
  let pU := CommAlgCat.ofHom (sectionPullback f U.unop)
  let pV := CommAlgCat.ofHom (sectionPullback f V.unop)
  let rY := (sectionAlgebraFunctor Y).map r
  let rX := (sectionAlgebraFunctor X).map s
  have he : rY ≫ pV = pU ≫ rX := by
    apply CommAlgCat.hom_ext
    exact (sectionPullback_naturality f r).symm
  change formsMap pV q (formsMap rY q w) = formsMap rX q (formsMap pU q w)
  rw [← formsMap_comp, ← formsMap_comp, he]

private theorem conormalQuotientPresheaf_map_mk {Z : Over complexBase} {C : Scheme.{0}}
    (i : C ⟶ Z.left) {U V : Z.left.Opensᵒᵖ} (r : U ⟶ V)
    (q : ℕ) (w : exteriorForms Z q U) :
    (Q i q).map r ((idealFormSubmodule ℂ (conormalIdeal Z i U) q).mkQ w) =
      (idealFormSubmodule ℂ (conormalIdeal Z i V) q).mkQ (sectionCoefficientExterior Z r q w) := by
  rw [sectionCoefficientExterior_eq Z r q]
  rfl

include g h in
def conormalQuotientPresheafToPushforward (q : ℕ) : Q c q ⟶ (P f).obj (Q d q) where
  app U := by
    let R := Y.left.ringCatSheaf.obj.obj U
    let M : ModuleCat R := (Q c q).obj U
    let N : ModuleCat R := ((P f).obj (Q d q)).obj U
    let l : M →ₗ[R] N := conormalQuotientPullback c d f g h U.unop q
    exact ConcreteCategory.ofHom (C := ModuleCat R) (X := M) (Y := N) l
  naturality {U V} r := by
    apply ConcreteCategory.hom_ext
    intro z
    let s := (F f).op.map r
    let Q' (W : Y.left.Opensᵒᵖ) := conormalQuotientPullback c d f g h W.unop q
    let p (W : Y.left.Opensᵒᵖ) := CommAlgCat.ofHom (sectionPullback f W.unop)
    let π := fun W => (idealFormSubmodule ℂ (conormalIdeal Y c W) q).mkQ
    let π' := fun W => (idealFormSubmodule ℂ (conormalIdeal X d W) q).mkQ
    obtain ⟨w, rfl⟩ := (idealFormSubmodule ℂ (conormalIdeal Y c U) q).mkQ_surjective z
    change Q' V ((Q c q).map r (π U w)) = (Q d q).map s (Q' U (π U w))
    have h' (W : Y.left.Opensᵒᵖ) (v : exteriorForms Y q W) :
        Q' W (π W v) = π' ((F f).op.obj W) (formsMap (p W) q v) := rfl
    rw [conormalQuotientPresheaf_map_mk c, h', h', conormalQuotientPresheaf_map_mk d]
    exact congrArg (π' ((F f).op.obj V)) (exteriorPullback_restriction f r q w)

include g h in
private def conormalTensorMapOnOpen (q : ℕ) (U : Y.left.Opensᵒᵖ) :
    (T c q).obj U ⟶ ((P f).obj (T d q)).obj U := by
  let R := Y.left.ringCatSheaf.obj.obj U
  let M : ModuleCat R := (T c q).obj U
  let N : ModuleCat R := ((P f).obj (T d q)).obj U
  let : Algebra (sectionRing Y U) (sectionRing X ((F f).op.obj U)) :=
    (sectionPullback f U.unop).toRingHom.toAlgebra
  let : IsScalarTower ℂ (sectionRing Y U) (sectionRing X ((F f).op.obj U)) :=
    IsScalarTower.of_algebraMap_eq (fun z => (sectionPullback f U.unop).commutes z |>.symm)
  let l : M →ₗ[R] N := logConormalTensorMap (K := ℂ) (A := sectionRing Y U)
    (B := sectionRing X ((F f).op.obj U)) _ _ (conormalIdeal_pullback c d f g h U.unop) q
  exact ConcreteCategory.ofHom (C := ModuleCat R) (X := M) (Y := N) l

include g h in
private theorem conormalTensorMapOnOpen_tmul (q : ℕ) (U : Y.left.Opensᵒᵖ)
    (a : conormalIdeal Y c U) (v : exteriorForms Y q U) :
    conormalTensorMapOnOpen c d f g h q U (a ⊗ₜ[sectionRing Y U] v) =
      (⟨sectionPullback f U.unop a.val, conormalIdeal_pullback c d f g h U.unop a.property⟩ :
        conormalIdeal X d ((F f).op.obj U)) ⊗ₜ[sectionRing X ((F f).op.obj U)]
          (formsMap (CommAlgCat.ofHom (sectionPullback f U.unop)) q v) := by
  let : Algebra (sectionRing Y U) (sectionRing X ((F f).op.obj U)) :=
    (sectionPullback f U.unop).toRingHom.toAlgebra
  let : IsScalarTower ℂ (sectionRing Y U) (sectionRing X ((F f).op.obj U)) :=
    IsScalarTower.of_algebraMap_eq (fun z => (sectionPullback f U.unop).commutes z |>.symm)
  exact logConormalTensorMap_tmul (K := ℂ) (A := sectionRing Y U)
    (B := sectionRing X ((F f).op.obj U)) _ _ (conormalIdeal_pullback c d f g h U.unop) q a v

include g h in
def conormalTensorPresheafToPushforward (q : ℕ) : T c q ⟶ (P f).obj (T d q) where
  app := conormalTensorMapOnOpen c d f g h q
  naturality {U V} r := by
    apply ModuleCat.MonoidalCategory.tensor_ext
      (M₁ := (conormalIdealPresheaf Y c).obj U) (M₂ := (exteriorModulePresheaf Y q).obj U)
    intro a v
    change conormalIdeal Y c U at a
    change exteriorForms Y q U at v
    let s := (F f).op.map r
    let L := fun W => conormalTensorMapOnOpen c d f g h q W
    let J := fun W => conormalIdeal X d ((F f).op.obj W)
    let a₀ : J U := ⟨sectionPullback f U.unop a.val, conormalIdeal_pullback c d f g h U.unop a.property⟩
    let v₀ := formsMap (CommAlgCat.ofHom (sectionPullback f U.unop)) q v
    let a₁ : conormalIdeal Y c V := (conormalIdealPresheaf Y c).map r a
    let v₁ : exteriorForms Y q V := (exteriorModulePresheaf Y q).map r v
    let a₂ : J V := (conormalIdealPresheaf X d).map s a₀
    let v₂ : exteriorForms X q ((F f).op.obj V) := (exteriorModulePresheaf X q).map s v₀
    change L V ((T c q).map r (a ⊗ₜ[sectionRing Y U] v)) =
      (T d q).map s (L U (a ⊗ₜ[sectionRing Y U] v))
    have hY : (T c q).map r (a ⊗ₜ[sectionRing Y U] v) = a₁ ⊗ₜ[sectionRing Y V] v₁ := rfl
    have hX : (T d q).map s (a₀ ⊗ₜ[sectionRing X ((F f).op.obj U)] v₀) =
        a₂ ⊗ₜ[sectionRing X ((F f).op.obj V)] v₂ := rfl
    have hU : L U (a ⊗ₜ[sectionRing Y U] v) =
        a₀ ⊗ₜ[sectionRing X ((F f).op.obj U)] v₀ :=
      conormalTensorMapOnOpen_tmul c d f g h q U a v
    have ha : (⟨sectionPullback f V.unop ((conormalIdealPresheaf Y c).map r a).val,
        conormalIdeal_pullback c d f g h V.unop ((conormalIdealPresheaf Y c).map r a).property⟩ :
        J V) = a₂ := by
      apply Subtype.ext
      exact congrArg (fun p => p a.val) (sectionPullback_naturality f r).symm
    have hv : formsMap (CommAlgCat.ofHom (sectionPullback f V.unop)) q
        ((exteriorModulePresheaf Y q).map r v) = v₂ :=
      exteriorPullback_restriction f r q v
    exact (congrArg (L V) hY).trans ((conormalTensorMapOnOpen_tmul c d f g h q V a₁ v₁).trans
      ((congrArg₂ (fun x y => x ⊗ₜ[sectionRing X ((F f).op.obj V)] y) ha hv).trans
        (hX.symm.trans (congrArg ((T d q).map s) hU.symm))))

include g h in
theorem conormalTensorPresheafToPushforward_app_tmul (q : ℕ) (U : Y.left.Opensᵒᵖ)
    (a : conormalIdeal Y c U) (v : exteriorForms Y q U) :
    (conormalTensorPresheafToPushforward c d f g h q).app U (a ⊗ₜ[sectionRing Y U] v) =
      (⟨sectionPullback f U.unop a.val, conormalIdeal_pullback c d f g h U.unop a.property⟩ :
        conormalIdeal X d ((F f).op.obj U)) ⊗ₜ[sectionRing X ((F f).op.obj U)]
          (formsMap (CommAlgCat.ofHom (sectionPullback f U.unop)) q v) :=
  conormalTensorMapOnOpen_tmul c d f g h q U a v

include g h in
theorem conormalWedgePresheaf_pullback_square (q : ℕ) :
    conormalWedgePresheaf Y c q ≫ conormalQuotientPresheafToPushforward c d f g h (q+1) =
      conormalTensorPresheafToPushforward c d f g h q ≫ (P f).map (conormalWedgePresheaf X d q) := by
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
    (M₁ := (conormalIdealPresheaf Y c).obj U) (M₂ := (exteriorModulePresheaf Y q).obj U)
  intro a w
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  change conormalQuotientPullback c d f g h U.unop (q+1)
      (idealQuotientLogWedge (conormalIdeal Y c U) q a w) =
    (conormalWedgePresheaf X d q).app ((F f).op.obj U)
      (conormalTensorMapOnOpen c d f g h q U (a ⊗ₜ[sectionRing Y U] w))
  rw [conormalTensorMapOnOpen_tmul]
  exact conormalQuotientPullback_wedge c d f g h U.unop q a w

include g h in
/-- The pullback of native coefficients restricts to a map of
the actual conormal kernel presheaves. -/
def conormalKernelPresheafToPushforward (q : ℕ) :
    kernel (conormalWedgePresheaf Y c q) ⟶ (P f).obj (kernel (conormalWedgePresheaf X d q)) := by
  let W := conormalWedgePresheaf Y c q
  let W' := conormalWedgePresheaf X d q
  let m := conormalTensorPresheafToPushforward c d f g h q
  let : (P f).IsRightAdjoint :=
    (PresheafOfModules.pullbackPushforwardAdjunction f.left.toRingCatSheafHom.hom).isRightAdjoint
  let e := PreservesKernel.iso (P f) W'
  refine kernel.lift ((P f).map W') (kernel.ι W ≫ m) ?_ ≫ e.inv
  rw [Category.assoc, ← conormalWedgePresheaf_pullback_square c d f g h q, kernel.condition_assoc]
  simp

include g h in
theorem conormalKernelPresheafToPushforward_inclusion (q : ℕ) :
    conormalKernelPresheafToPushforward c d f g h q ≫ (P f).map (kernel.ι (conormalWedgePresheaf X d q)) =
      kernel.ι (conormalWedgePresheaf Y c q) ≫ conormalTensorPresheafToPushforward c d f g h q := by
  unfold conormalKernelPresheafToPushforward
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

include g h in
/-- The literal inverse image of the sheafified conormal kernel
maps to the sheafified conormal kernel of the pulled back boundary. -/
def conormalKernelSheafPullback (q : ℕ) :
    (Scheme.Modules.pullback f.left).obj
      ((PresheafOfModules.sheafification (𝟙 Y.left.ringCatSheaf.obj)).obj (kernel (conormalWedgePresheaf Y c q))) ⟶
    (PresheafOfModules.sheafification (𝟙 X.left.ringCatSheaf.obj)).obj (kernel (conormalWedgePresheaf X d q)) := by
  let W := kernel (conormalWedgePresheaf Y c q)
  let W' := kernel (conormalWedgePresheaf X d q)
  let adj := PresheafOfModules.pullbackPushforwardAdjunction f.left.toRingCatSheafHom.hom
  let P := (adj.homEquiv W W').symm (conormalKernelPresheafToPushforward c d f g h q)
  let e := SheafOfModules.sheafificationCompPullback f.left.toRingCatSheafHom
  exact e.hom.app W ≫ (PresheafOfModules.sheafification (𝟙 X.left.ringCatSheaf.obj)).map P

#print axioms conormalWedgePresheaf_pullback_square
#print axioms conormalKernelSheafPullback

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
