import MumfordUpstream.FiniteCoverSheetCompactTrace
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
import OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

/-! # Trace of a class extended from one clopen sheet -/

namespace MumfordUpstream.FiniteCoverSheetExcision

open CategoryTheory Limits TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open MumfordUpstream.FiniteCoverSheetCompactTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {E X : TopCat.{0}} [T2Space E] [T2Space X] {p : E ⟶ X} (P : FiniteCover p)
  (U : Opens E) (e : X ≅ TopCat.of U) (he : IsProperMap e.hom)
  (hj : (e.hom ≫ U.inclusion') ≫ p = 𝟙 X)
  (hcl : IsClosed (U : Set E))

private abbrev j := e.hom ≫ U.inclusion'
private abbrev A (K : Compacts U) := openSupportImage U K
private abbrev B (K : Compacts U) := Compacts.map p p.hom.continuous (A U K)
private abbrev C (K : Compacts U) := properCompactPreimage e.hom he K

private theorem range_j : Set.range (j U e) = U := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (e.hom z).property
  · intro hx
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective (⟨x, hx⟩ : U)
    exact ⟨z, congrArg Subtype.val hz⟩

include hj in
private theorem support_eq (K : Compacts U) : B (p := p) U K = C U e he K := by
  apply Compacts.ext
  ext x
  have hp (y : X) : p (e.hom y).val = y := congrArg (fun t : X ⟶ X => t y) hj
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, hux⟩
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective u
    have hz' : z = x := (hp z).symm.trans ((congrArg (fun a : U => p a.val) hz).trans hux)
    change e.hom x ∈ (K : Set U)
    exact (hz' ▸ hz).symm ▸ hu
  · intro hx
    exact ⟨(e.hom x).val, ⟨e.hom x, hx, rfl⟩, hp x⟩

private def transport {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) :
    compactSupportCochainStage Q Z K ⟶ compactSupportCochainStage Q Z L :=
  eqToHom (congrArg (compactSupportCochainStage Q Z) h)

private theorem transport_inclusion {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) :
    transport h ≫ compactSupportCochainStageInclusion Q Z L =
      compactSupportCochainStageInclusion Q Z K := by
  subst L
  exact Category.id_comp _

private theorem transport_ι {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) (n : ℕ) :
    HomologicalComplex.homologyMap (transport h) n ≫ compactSupportCohomologyι Q Z L n =
      compactSupportCohomologyι Q Z K n := by
  subst L
  change HomologicalComplex.homologyMap (𝟙 _) n ≫ _ = _
  rw [HomologicalComplex.homologyMap_id, Category.id_comp]

include hcl in
private theorem stage_sheet_eq (K : Compacts U) :
    compactStageTrace P (A U K) ≫ transport (support_eq U e he hj K) =
      compactSupportOpenStageRestriction U K ≫ compactSupportProperStagePullback Q e.hom he K := by
  let a := compactStageTrace P (A U K)
  let b := transport (support_eq U e he hj K)
  let c := compactSupportOpenStageRestriction U K
  let d := compactSupportProperStagePullback Q e.hom he K
  let I := compactSupportCochainStageInclusion Q X (C U e he K)
  have hJ : IsClopen (Set.range (j U e)) := by
    rw [range_j]
    exact ⟨hcl, U.isOpen⟩
  have hK : (A U K : Set E) ⊆ Set.range (j U e) := by
    rw [range_j]
    rintro _ ⟨z, hz, rfl⟩
    exact z.property
  have ha : a ≫ compactSupportCochainStageInclusion Q X (B (p := p) U K) =
      compactSupportCochainStageInclusion Q E (A U K) ≫ Functor.singularPullback Q (j U e) := by
    unfold a
    rw [compactStageTrace_eq_sheet P (j U e) hj hJ (A U K) hK, relativeCochainInclusion_naturality]
  have hb : b ≫ I = compactSupportCochainStageInclusion Q X (B (p := p) U K) := transport_inclusion _
  have hc := compactSupportOpenStageRestriction_inclusion U K
  have hd := compactSupportProperStagePullback_inclusion Q e.hom he K
  apply (cancel_mono I).mp
  change (a ≫ b) ≫ I = (c ≫ d) ≫ I
  rw [Category.assoc a, hb, ha, Category.assoc c, hd, ← Category.assoc c, hc,
    Category.assoc, ← Functor.singularPullback_comp]

include hj hcl in
/-- Trace after actual extension of compact support from one clopen
sheet is its actual inverse-sheet pullback. -/
theorem compactTrace_extension_sheet (n : ℕ) :
    compactSupportOpenExtension U n ≫ HomologicalComplex.homologyMap (compactTrace P) n =
      compactSupportedCohomologyProperPullback Q e.hom he n := by
  apply compactSupportedCohomology_hom_ext Q (TopCat.of U) n
  intro K
  let a := compactSupportOpenStageIso U K n
  let b := HomologicalComplex.homologyMap (compactStageTrace P (A U K)) n
  let c := HomologicalComplex.homologyMap (transport (support_eq U e he hj K)) n
  let d := compactSupportProperStageCohomologyPullback Q e.hom he K n
  let I := compactSupportCohomologyι Q X (C U e he K) n
  have hb : compactSupportCohomologyι Q E (A U K) n ≫ HomologicalComplex.homologyMap (compactTrace P) n =
      b ≫ compactSupportCohomologyι Q X (B (p := p) U K) n := by
    change HomologicalComplex.homologyMap (compactSupportCochainι Q E (A U K)) n ≫ _ =
      b ≫ HomologicalComplex.homologyMap (compactSupportCochainι Q X (B (p := p) U K)) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, compactTrace_stage]
  have h := congrArg (fun m => HomologicalComplex.homologyMap m n) (stage_sheet_eq P U e he hj hcl K)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  have h' : b ≫ c = a.hom ≫ d := h
  rw [compactSupportCohomologyι_openExtension_assoc, hb, compactSupportCohomologyι_properPullback]
  change a.inv ≫ b ≫ compactSupportCohomologyι Q X (B (p := p) U K) n = d ≫ I
  rw [← transport_ι (support_eq U e he hj K) n]
  change a.inv ≫ b ≫ c ≫ I = d ≫ I
  rw [← Category.assoc b, h', Category.assoc, a.inv_hom_id_assoc]

#print axioms compactTrace_extension_sheet

end

end MumfordUpstream.FiniteCoverSheetExcision
