import MumfordUpstream.HolomorphicFreeModuleGenerators
import MumfordUpstream.RingedFreeSectionGenerators

/-! Every section of an analytified finite free module has coordinates
in the original algebraic generators, with native holomorphic scalars. -/

namespace MumfordUpstream.HolomorphicFreeModuleGenerators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.RingedFreeSectionGenerators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev H := Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev L := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev adj := Holomorphic.StructureMorphism.holomorphicModuleAnalytificationAdjunction X
private abbrev T := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X

variable {I : Type} [Fintype I] [DecidableEq I] (M : X.left.Modules)
  (e : M ≅ SheafOfModules.free (R := X.left.ringCatSheaf) I)

/-- The actual analytic unit image of one algebraic generator, restricted
from the whole space to the indicated analytic open. -/
def analyticGeneratorOn (V : Opens (T X)) (i : I) : ((L X).obj M).val.obj (op V) := by
  let u : ((L X).obj M).val.obj (op (⊤ : Opens (T X))) :=
    ((adj X).unit.app M).val.app (op ⊤)
      (e.inv.val.app (op ⊤) ((SheafOfModules.freeSection (R := X.left.ringCatSheaf) i).val (op ⊤)))
  let r : op (⊤ : Opens (T X)) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
  exact ((L X).obj M).val.map r u

private def transportedFrame : (L X).obj M ≅ SheafOfModules.free (R := H X) I :=
  (L X).mapIso e ≪≫ analyticFreeModuleIso X I

private theorem transportedFrame_generator (V : Opens (T X)) (i : I) :
    (transportedFrame X M e).hom.val.app (op V) (analyticGeneratorOn X M e V i) =
      (SheafOfModules.freeSection (R := H X) i).val (op V) := by
  let E := transportedFrame X M e
  let s := (SheafOfModules.freeSection (R := X.left.ringCatSheaf) i).val (op ⊤)
  let u : ((L X).obj M).val.obj (op (⊤ : Opens (T X))) :=
    ((adj X).unit.app M).val.app (op ⊤) (e.inv.val.app (op ⊤) s)
  let F := SheafOfModules.evaluation.{0} X.left.ringCatSheaf (op ⊤)
  have he : e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) s) = s := by
    exact Iso.inv_hom_id_apply (F.mapIso e) s
  have hn := congrArg (fun f => f.val.app (op ⊤) (e.inv.val.app (op ⊤) s))
    ((adj X).unit.naturality e.hom)
  change ((adj X).unit.app (SheafOfModules.free (R := X.left.ringCatSheaf) I)).val.app (op ⊤)
      (e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) s)) =
    ((L X).map e.hom).val.app (op ⊤) u at hn
  rw [he] at hn
  have hTop : E.hom.val.app (op ⊤) u = (SheafOfModules.freeSection (R := H X) i).val (op ⊤) := by
    change (analyticFreeModuleIso X I).hom.val.app (op ⊤)
      (((L X).map e.hom).val.app (op ⊤) u) = _
    rw [← hn]
    exact analyticFreeModuleIso_generator X i ⊤
  let r : op (⊤ : Opens (T X)) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
  change E.hom.val.app (op V) (((L X).obj M).val.map r u) = _
  refine (PresheafOfModules.naturality_apply E.hom.val r u).trans ?_
  exact (congrArg (fun w => (SheafOfModules.free (R := H X) I).val.map r w) hTop).trans
    ((SheafOfModules.freeSection (R := H X) i).property r)

/-- Actual local analytic sections of an analytified finite free module
are finite linear combinations of the original algebraic generators. -/
theorem analyticFiniteFreeSections_sum_generators (V : Opens (T X))
    (s : ((L X).obj M).val.obj (op V)) :
    ∃ c : I → (H X).obj.obj (op V), ∑ i : I, c i • analyticGeneratorOn X M e V i = s := by
  let E := transportedFrame X M e
  let v := E.hom.val.app (op V) s
  let c := ringedFreeSectionsCoordinates (X := TopCat.of (T X)) (H X) V I v
  refine ⟨c,?_⟩
  let F := SheafOfModules.evaluation.{0} (H X) (op V)
  apply ((F.mapIso E).toLinearEquiv).injective
  change E.hom.val.app (op V) (∑ i : I, c i • analyticGeneratorOn X M e V i) = v
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
    (ringedFreeSections_sum_generators (X := TopCat.of (T X)) (H X) V v)
  have hg : E.hom.val.app (op V) (analyticGeneratorOn X M e V i) =
      (SheafOfModules.freeSection (R := H X) i).val (op V) := transportedFrame_generator X M e V i
  rw [map_smul,hg]

#print axioms analyticFiniteFreeSections_sum_generators

end
end MumfordUpstream.HolomorphicFreeModuleGenerators
