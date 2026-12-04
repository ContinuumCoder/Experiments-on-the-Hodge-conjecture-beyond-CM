import MumfordUpstream.FiniteCoverCochainTrace
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

/-! # The finite covering trace retains actual cochain support -/

namespace MumfordUpstream.FiniteCoverRelativeTrace

open CategoryTheory Limits TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R (T : TopCat.{0}) (A : Set T) := relativeSingularCochains Q T A
private abbrev incl (T : TopCat.{0}) (A : Set T) := relativeCochainInclusion Q T A

variable {E X : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)

private abbrev W (V : Opens X) := (Opens.map p).obj V

/-- A cochain vanishing off the inverse image of a closed set has trace
vanishing off that closed set. This is an actual map of the relative
cochain complexes, built before taking cohomology. -/
def relativeTrace (V : Opens X) :
    R E (W (p := p) V : Set E) ⟶ R X (V : Set X) :=
  kernel.lift _ (incl E (W (p := p) V : Set E) ≫ trace P) (by
    change (incl E (W (p := p) V : Set E) ≫ trace P) ≫
      Functor.singularPullback Q V.inclusion' = 0
    rw [Category.assoc, trace_restrict, ← Category.assoc]
    exact (congrArg (fun u => u ≫ trace (restrictCover P V))
      (relativeCochainInclusion_restriction Q E (W (p := p) V : Set E))).trans (by simp))

@[reassoc]
theorem relativeTrace_inclusion (V : Opens X) :
    relativeTrace P V ≫ incl X (V : Set X) = incl E (W (p := p) V : Set E) ≫ trace P :=
  kernel.lift_ι _ _ _

private def relativeSubset (T : TopCat.{0}) {A B : Set T} (h : A ⊆ B) :
    R T B ⟶ R T A :=
  relativeSingularCochainsMap Q (𝟙 T) h

private theorem relativeSubset_inclusion (T : TopCat.{0}) {A B : Set T} (h : A ⊆ B) :
    relativeSubset T h ≫ incl T A = incl T B := by
  rw [relativeSubset, relativeCochainInclusion_naturality, Functor.singularPullback_id, Category.comp_id]

/-- Trace is compatible with all inclusions of actual supports. -/
theorem relativeTrace_subset {U V : Opens X} (h : U ≤ V) :
    relativeSubset E (show (W (p := p) U : Set E) ⊆ W (p := p) V from fun _ hx => h hx) ≫
        relativeTrace P U =
      relativeTrace P V ≫ relativeSubset X (show (U : Set X) ⊆ V from h) := by
  apply (cancel_mono (incl X (U : Set X))).mp
  rw [Category.assoc, relativeTrace_inclusion, ← Category.assoc, relativeSubset_inclusion,
    Category.assoc, relativeSubset_inclusion, relativeTrace_inclusion]

/-- On the stage indexed by a compact set of the covering space, the
actual trace is supported on its compact image. -/
def compactStageTrace [T2Space X] (K : Compacts E) :
    compactSupportCochainStage Q E K ⟶ compactSupportCochainStage Q X (Compacts.map p p.hom.continuous K) :=
  let L := Compacts.map p p.hom.continuous K
  let V : Opens X := ⟨(L : Set X)ᶜ, L.isCompact.isClosed.isOpen_compl⟩
  relativeSubset E (A := (W (p := p) V : Set E)) (B := (K : Set E)ᶜ)
    (fun x hx hk => hx ⟨x, hk, rfl⟩) ≫ relativeTrace P V

@[reassoc]
theorem compactStageTrace_inclusion [T2Space X] (K : Compacts E) :
    compactStageTrace P K ≫ compactSupportCochainStageInclusion Q X (Compacts.map p p.hom.continuous K) =
      compactSupportCochainStageInclusion Q E K ≫ trace P := by
  let L := Compacts.map p p.hom.continuous K
  let V : Opens X := ⟨(L : Set X)ᶜ, L.isCompact.isClosed.isOpen_compl⟩
  change (relativeSubset E (A := (W (p := p) V : Set E)) (B := (K : Set E)ᶜ) _ ≫ relativeTrace P V) ≫
    incl X (V : Set X) = incl E ((K : Set E)ᶜ) ≫ trace P
  rw [Category.assoc, relativeTrace_inclusion, ← Category.assoc, relativeSubset_inclusion]

private abbrev image (K : Compacts E) := Compacts.map p p.hom.continuous K

private theorem compactStageTrace_natural [T2Space X] {K L : Compacts E} (h : K ≤ L) :
    compactSupportCochainMap Q h ≫ compactStageTrace P L =
      compactStageTrace P K ≫ compactSupportCochainMap Q (show image (p := p) K ≤ image (p := p) L from Set.image_mono h) := by
  apply (cancel_mono (compactSupportCochainStageInclusion Q X (image (p := p) L))).mp
  rw [Category.assoc, compactStageTrace_inclusion, compactSupportCochainMap_inclusion_assoc,
    Category.assoc, compactSupportCochainMap_inclusion, compactStageTrace_inclusion]

/-- The cover trace on the genuine colimit of relative singular cochains
with compact support. -/
def compactTrace [T2Space X] :
    compactSupportedCochains Q E ⟶ compactSupportedCochains Q X :=
  colimit.desc (compactSupportCochainDiagram Q E) {
    pt := compactSupportedCochains Q X
    ι := { app := fun K => compactStageTrace P K ≫ compactSupportCochainι Q X (image (p := p) K)
           naturality := fun {K L} r => by
             change compactSupportCochainMap Q (leOfHom r) ≫ compactStageTrace P L ≫
               compactSupportCochainι Q X (image (p := p) L) =
               (compactStageTrace P K ≫ compactSupportCochainι Q X (image (p := p) K)) ≫ 𝟙 _
             rw [Category.comp_id, ← Category.assoc, compactStageTrace_natural,
               Category.assoc, compactSupportCochainMap_ι] } }

@[reassoc]
theorem compactTrace_stage [T2Space X] (K : Compacts E) :
    compactSupportCochainι Q E K ≫ compactTrace P =
      compactStageTrace P K ≫ compactSupportCochainι Q X (image (p := p) K) :=
  colimit.ι_desc _ K

/-- Forgetting supports gives the original trace, as an exact equality of
the two native cochain maps. -/
theorem compactTrace_forget [T2Space X] :
    compactTrace P ≫ compactSupportedCochainForget Q X =
      compactSupportedCochainForget Q E ≫ trace P := by
  apply colimit.hom_ext
  intro K
  change compactSupportCochainι Q E K ≫ compactTrace P ≫ compactSupportedCochainForget Q X =
    compactSupportCochainι Q E K ≫ compactSupportedCochainForget Q E ≫ trace P
  rw [compactTrace_stage_assoc, compactSupportCochainι_forget, compactSupportCochainι_forget_assoc,
    compactStageTrace_inclusion]

#print axioms relativeTrace_inclusion
#print axioms relativeTrace_subset
#print axioms compactStageTrace_inclusion
#print axioms compactTrace_forget

end

end MumfordUpstream.FiniteCoverRelativeTrace
