import MumfordUpstream.CartierPoleMapFromSquare
import MumfordUpstream.CartierTautologicalSection
import MumfordUpstream.NormalizedCartierUnitSection
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackUnitMonoidal
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSections

/-! The native inverse ideal square preserves the regular unit
section under the literal structure-sheaf pullback. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory MonoidalCategory BraidedCategory AlgebraicGeometry
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

local instance tautologicalPullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance tautologicalPullbackSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev S := Invertible.Scheme.Modules.unitObj
private abbrev I {X D : Scheme.{0}} (c : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) := Dual.Scheme.Modules.dualObj (I c)
private abbrev i {X D : Scheme.{0}} (c : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c

private theorem pullback_unitComparison {X Y : Scheme.{0}} (f : Y ⟶ X) :
    let F := Scheme.Modules.pullback f
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
    ((Functor.Monoidal.εIso F).symm ≪≫ TensorSections.monoidalUnitObjIso Y).hom =
      F.map (TensorSections.monoidalUnitObjIso X).hom ≫
        (LineBundle.OpenRestriction.Cycles.modulePullbackUnitIso f).hom := by
  exact congrArg Iso.hom (PullbackUnitMonoidal.Scheme.Modules.pullback_monoidalUnitObjIso f)

private theorem pullback_dualEvaluation {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (h : Invertible.Scheme.Modules.IsInvertible M) (j : M ⟶ S X) :
    let F := Scheme.Modules.pullback f
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
    let e := TensorSections.monoidalTensorObjIso M (Dual.Scheme.Modules.dualObj M) ≪≫
      InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso h ≪≫
      (TensorSections.monoidalUnitObjIso X).symm
    (F.obj M ◁ ((Functor.Monoidal.εIso F).hom ≫ F.map (dualSectionOfHom j))) ≫
      (Functor.Monoidal.μIso F M (Dual.Scheme.Modules.dualObj M)).hom ≫ F.map e.hom ≫
        (Functor.Monoidal.εIso F).inv =
      (ρ_ (F.obj M)).hom ≫ F.map (j ≫ (TensorSections.monoidalUnitObjIso X).inv) ≫
        (Functor.Monoidal.εIso F).inv := by
  dsimp only
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  let k := TensorSections.monoidalUnitObjIso X
  let e := TensorSections.monoidalTensorObjIso M (Dual.Scheme.Modules.dualObj M) ≪≫
      InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso h ≪≫ k.symm
  have hEval : (M ◁ dualSectionOfHom j) ≫ e.hom = (ρ_ M).hom ≫ j ≫ k.inv := by
    change (M ◁ dualSectionOfHom j) ≫ (TensorFrameSections.dualPairing M ≫ k.inv) =
      (ρ_ M).hom ≫ j ≫ k.inv
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun p => p ≫ k.inv) (dualSectionOfHom_eval j)).trans (Category.assoc _ _ _))
  change (F.obj M ◁ ((Functor.Monoidal.εIso F).hom ≫ F.map (dualSectionOfHom j))) ≫
      Functor.LaxMonoidal.μ F M (Dual.Scheme.Modules.dualObj M) ≫ F.map e.hom ≫
        (Functor.Monoidal.εIso F).inv = _
  rw [whiskerLeft_comp,Category.assoc,Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← F.map_comp_assoc,hEval,F.map_comp,Category.assoc,Functor.LaxMonoidal.right_unitality_assoc]
  rfl

theorem cartierPoleMapFromSquare_tautological {X Y D G : Scheme.{0}}
    (c : D ⟶ X) (j : G ⟶ Y) (f : Y ⟶ X) (g : G ⟶ D)
    (h : g ≫ c = j ≫ f) (hc : Invertible.Scheme.Modules.IsInvertible (I c))
    (hj : Invertible.Scheme.Modules.IsInvertible (I j))
    (hβ : let A := (Scheme.Modules.pullback f).obj (I c); (β_ A A).hom = 𝟙 (A ⊗ A)) :
    let F := Scheme.Modules.pullback f
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
    dualSectionOfHom (i j) ≫ cartierPoleMapFromSquare c j f g h hc hj =
      (Functor.Monoidal.εIso F).hom ≫ F.map (dualSectionOfHom (i c)) := by
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  let k := TensorSections.monoidalUnitObjIso X
  let k' := TensorSections.monoidalUnitObjIso Y
  let μ := Functor.Monoidal.εIso F
  let E := TensorSections.monoidalTensorObjIso (I c) (P c) ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hc ≪≫ k.symm
  let E' := TensorSections.monoidalTensorObjIso (I j) (P j) ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hj ≪≫ k'.symm
  let e := Functor.Monoidal.μIso F (I c) (P c) ≪≫ F.mapIso E ≪≫ μ.symm
  let a := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h
  have hi : a ≫ i j ≫ k'.inv = F.map (i c ≫ k.inv) ≫ μ.inv := by
    rw [← Category.assoc,IdealPullbackMap.BundleCycles.schemeIdealPullbackMap_inclusion]
    have hu := pullback_unitComparison f
    change μ.inv ≫ k'.hom = F.map k.hom ≫ (LineBundle.OpenRestriction.Cycles.modulePullbackUnitIso f).hom at hu
    rw [F.map_comp]
    apply (cancel_mono k'.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,hu]
    have hh := (F.mapIso k).inv_hom_id
    change F.map k.inv ≫ F.map k.hom = 𝟙 (F.obj (S X)) at hh
    rw [reassoc_of% hh]
  refine inverseTensorMap_preserves_section e E' a _ _ _ _ _ hi ?_ ?_
    (cartierPoleMapFromSquare_evaluation c j f g h hc hj hβ)
  · exact pullback_dualEvaluation f hc (i c)
  · change (I j ◁ dualSectionOfHom (i j)) ≫ (TensorFrameSections.dualPairing (I j) ≫ k'.inv) =
        (ρ_ (I j)).hom ≫ i j ≫ k'.inv
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun p => p ≫ k'.inv) (dualSectionOfHom_eval (i j))).trans (Category.assoc _ _ _))

#print axioms cartierPoleMapFromSquare_tautological

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
