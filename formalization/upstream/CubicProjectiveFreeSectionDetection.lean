import MumfordUpstream.CubicProjectiveFreeSections
import OAI.AlgebraicGeometry.SheafCohomology.Projective.UnitHomTopSections

/-! # Detecting maps of finite free module sheaves on top sections -/

namespace MumfordUpstream.CubicProjectiveFreeSectionDetection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CubicProjectiveFreeSections
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

private abbrev freeOn (X : Scheme.{0}) (I : Type) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) I

private def freeTopGenerator (X : Scheme.{0}) {I : Type} (j : I) :
    (sectionEvaluation X ⊤).obj (freeOn X I) :=
  (SheafOfModules.freeSection (R := X.ringCatSheaf) j).val (op ⊤)

private theorem evaluation_free_injective {X : Scheme.{0}} {I : Type} {N : X.Modules} :
    Function.Injective (fun f : freeOn X I ⟶ N => (sectionEvaluation X ⊤).map f) := by
  intro f g h
  apply N.freeHomEquiv.injective
  funext j
  apply (UnitHomTopSections.moduleSectionsEquivTop N).injective
  change (N.freeHomEquiv f j).val (op ⊤) = (N.freeHomEquiv g j).val (op ⊤)
  have hf := congrArg (fun s => s.val (op ⊤)) (SheafOfModules.freeHomEquiv_apply (M := N) f j)
  have hg := congrArg (fun s => s.val (op ⊤)) (SheafOfModules.freeHomEquiv_apply (M := N) g j)
  exact hf.trans ((ConcreteCategory.congr_hom h (freeTopGenerator X j)).trans hg.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_free_surjective {X : Scheme.{0}} {I : Type} [Fintype I] {N : X.Modules} :
    Function.Surjective (fun f : freeOn X I ⟶ N => (sectionEvaluation X ⊤).map f) := by
  classical
  intro u
  let F := sectionEvaluation X ⊤
  let e := UnitHomTopSections.moduleSectionsEquivTop N
  let f := N.freeHomEquiv.symm (fun j => e.symm (u (freeTopGenerator X j)))
  refine ⟨f, ?_⟩
  apply ModuleCat.hom_ext
  let C := finiteFreeSectionsLinearEquiv X ⊤ I
  let b := (Pi.basisFun Γ(X, ⊤) I).map C.symm
  apply b.ext
  intro j
  have hj : b j = freeTopGenerator X j := by
    apply C.injective
    change C (C.symm ((Pi.basisFun Γ(X, ⊤) I) j)) = _
    rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    exact (finiteFreeSectionsLinearEquiv_generator X ⊤ j).symm
  rw [hj]
  have hMap : N.freeHomEquiv f j = e.symm (u (freeTopGenerator X j)) :=
    congrFun (N.freeHomEquiv.apply_symm_apply _) j
  have hApply : e (N.freeHomEquiv f j) = u (freeTopGenerator X j) :=
    (congrArg e hMap).trans (e.apply_symm_apply _)
  change (F.map f).hom (freeTopGenerator X j) = _
  rw [SheafOfModules.freeHomEquiv_apply] at hApply
  exact hApply

theorem evaluation_framed_injective {X : Scheme.{0}} {M N : X.Modules} {I : Type}
    (e : M ≅ freeOn X I) :
    Function.Injective (fun f : M ⟶ N => (sectionEvaluation X ⊤).map f) := by
  intro f g h
  let F := sectionEvaluation X ⊤
  apply (cancel_epi e.inv).mp
  apply evaluation_free_injective
  exact (F.map_comp _ _).trans ((congrArg (F.map e.inv ≫ ·) h).trans (F.map_comp _ _).symm)

theorem evaluation_framed_surjective {X : Scheme.{0}} {M N : X.Modules} {I : Type} [Fintype I]
    (e : M ≅ freeOn X I) :
    Function.Surjective (fun f : M ⟶ N => (sectionEvaluation X ⊤).map f) := by
  intro u
  let F := sectionEvaluation X ⊤
  obtain ⟨g, hg⟩ := evaluation_free_surjective (F.map e.inv ≫ u)
  refine ⟨e.hom ≫ g, ?_⟩
  calc
    F.map (e.hom ≫ g) = F.map e.hom ≫ F.map g := F.map_comp _ _
    _ = F.map e.hom ≫ F.map e.inv ≫ u := congrArg (F.map e.hom ≫ ·) hg
    _ = F.map (e.hom ≫ e.inv) ≫ u :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) (F.map_comp _ _).symm)
    _ = u :=
      (congrArg (· ≫ u) ((congrArg F.map e.hom_inv_id).trans (F.map_id _))).trans (Category.id_comp _)

theorem isIso_of_bijective_top_of_free_frames {X : Scheme.{0}} {M N : X.Modules}
    {I J : Type} [Fintype J] (eM : M ≅ freeOn X I) (eN : N ≅ freeOn X J)
    (f : M ⟶ N) (h : Function.Bijective ((sectionEvaluation X ⊤).map f)) : IsIso f := by
  let F := sectionEvaluation X ⊤
  let : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  obtain ⟨g, hg⟩ := evaluation_framed_surjective eN (inv (F.map f))
  refine ⟨g, ?_, ?_⟩
  · apply evaluation_framed_injective eM
    exact (F.map_comp _ _).trans ((congrArg (F.map f ≫ ·) hg).trans
      ((IsIso.hom_inv_id (F.map f)).trans (F.map_id _).symm))
  · apply evaluation_framed_injective eN
    exact (F.map_comp _ _).trans ((congrArg (· ≫ F.map f) hg).trans
      ((IsIso.inv_hom_id (F.map f)).trans (F.map_id _).symm))

#print axioms isIso_of_bijective_top_of_free_frames

end

end MumfordUpstream.CubicProjectiveFreeSectionDetection
