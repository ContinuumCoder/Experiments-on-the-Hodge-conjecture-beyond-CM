import MumfordUpstream.AlgebraicExteriorToPushforward
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleSectionNormalization

/-! The structure-linear exterior pullback and the original algebraic
de Rham pullback agree on the underlying additive sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev J (X : Over complexBase) := Opens.grothendieckTopology X.left
private abbrev F (X : Over complexBase) := sheafCompose (J X) (forget₂ C A)
private abbrev E (X : Over complexBase) := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X

private theorem deRhamSheafDirectImage_unit {X Y : Over complexBase} (f : X ⟶ Y) :
    (Sheaf.CochainPullback.sheafificationComplexAdjunction Y).unit.app
        (Algebraic.Sheaves.deRhamPresheafComplex Y) ≫
      ((sheafToPresheaf (J Y) C).mapHomologicalComplex (.up ℕ)).map
        (Sheaf.CochainPullback.deRhamSheafDirectImage f) =
      Sheaf.CochainPullback.presheafToDirectImageSheafComplex f :=
  ((Sheaf.CochainPullback.sheafificationComplexAdjunction Y).homEquiv _ _).apply_symm_apply _

theorem exteriorModuleSheafToPushforward_forget {X Y : Over complexBase} (f : X ⟶ Y) (q : ℕ) :
    (E Y q).hom ≫ (F Y).map ((Sheaf.CochainPullback.deRhamSheafDirectImage f).f q) =
    (SheafOfModules.toSheaf.{0} Y.left.ringCatSheaf).map (exteriorModuleSheafToPushforward f q) ≫
      (TopCat.Sheaf.pushforward A f.left.base).map (E X q).hom := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J Y) _ _
    ((TopCat.Sheaf.pushforward A f.left.base).obj
      ((F X).obj ((Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X q))).property
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  obtain ⟨a,rfl⟩ := (Exterior.Forms.exteriorFormsEquiv Γ(Y.left, U.unop) q).surjective a
  let V := f.left ⁻¹ᵁ U.unop
  let s := Algebraic.Sheaves.sectionPullback f U.unop
  let w := Algebraic.Forms.pullback s q a
  change ((Sheaf.CochainPullback.deRhamSheafDirectImage f).f q).hom.app U
      ((E Y q).hom.hom.app U (AnalytifiedForm.exteriorFormSheafSection Y U.unop q a)) =
    (E X q).hom.hom.app (op V)
      ((exteriorModuleSheafToPushforward f q).val.app U
        (AnalytifiedForm.exteriorFormSheafSection Y U.unop q a))
  rw [Exterior.ModuleSectionNormalization.exteriorFormsModuleSheafForgetIso_section]
  have hu := congrArg (fun k => (k.f q).app U a) (deRhamSheafDirectImage_unit f)
  change ((Sheaf.CochainPullback.deRhamSheafDirectImage f).f q).hom.app U
      ((toSheafify (J Y) (Algebraic.Sheaves.formPresheaf Y q)).app U a) =
    (toSheafify (J X) (Algebraic.Sheaves.formPresheaf X q)).app (op V) w at hu
  rw [hu]
  have h := exteriorModuleSheafToPushforward_native f q U.unop
    (Exterior.Forms.exteriorFormsEquiv Γ(Y.left, U.unop) q a)
  have hv := Exterior.Forms.exteriorFormsEquiv_naturality Γ(Y.left, U.unop) s q a
  rw [← hv] at h
  change (exteriorModuleSheafToPushforward f q).val.app U
      (AnalytifiedForm.exteriorFormSheafSection Y U.unop q a) =
    AnalytifiedForm.exteriorFormSheafSection X V q w at h
  rw [h,Exterior.ModuleSectionNormalization.exteriorFormsModuleSheafForgetIso_section]

#print axioms exteriorModuleSheafToPushforward_forget

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
