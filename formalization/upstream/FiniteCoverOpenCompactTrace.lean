import MumfordUpstream.FiniteCoverRelativeTrace
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

/-! # The compact-support covering trace commutes with open extension -/

namespace MumfordUpstream.FiniteCoverOpenCompactTrace

open CategoryTheory Limits TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {E X : TopCat.{0}} [T2Space E] [T2Space X] {p : E ⟶ X} (P : FiniteCover p) (V : Opens X)

private abbrev W := (Opens.map p).obj V
private abbrev g := inverseImageOpenMap p V
private abbrev L (K : Compacts (W (p := p) V)) := Compacts.map (g V) (g V).hom.continuous K
private abbrev amb (K : Compacts (W (p := p) V)) :=
  Compacts.map p p.hom.continuous (openSupportImage (W (p := p) V) K)

omit [T2Space E] [T2Space X] in
private theorem image_eq (K : Compacts (W (p := p) V)) :
    amb (p := p) V K = openSupportImage V (L (p := p) V K) := by
  apply Compacts.ext
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨g V z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y', ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z.val, ⟨z, hz, rfl⟩, rfl⟩

private def transport {T : TopCat.{0}} {K L : Compacts T} (h : K = L) :
    compactSupportCochainStage Q T K ⟶ compactSupportCochainStage Q T L :=
  eqToHom (congrArg (compactSupportCochainStage Q T) h)

private theorem transport_inclusion {T : TopCat.{0}} {K L : Compacts T} (h : K = L) :
    transport h ≫ compactSupportCochainStageInclusion Q T L =
      compactSupportCochainStageInclusion Q T K := by
  subst L
  exact Category.id_comp _

private theorem transport_ι {T : TopCat.{0}} {K L : Compacts T} (h : K = L) (n : ℕ) :
    HomologicalComplex.homologyMap (transport h) n ≫ compactSupportCohomologyι Q T L n =
      compactSupportCohomologyι Q T K n := by
  subst L
  change HomologicalComplex.homologyMap (𝟙 _) n ≫ _ = _
  rw [HomologicalComplex.homologyMap_id, Category.id_comp]

omit [T2Space E] in
private theorem stage_square (K : Compacts (W (p := p) V)) :
    compactSupportOpenStageRestriction (W (p := p) V) K ≫ compactStageTrace (restrictCover P V) K =
    compactStageTrace P (openSupportImage (W (p := p) V) K) ≫
      transport (image_eq (p := p) V K) ≫ compactSupportOpenStageRestriction V (L (p := p) V K) := by
  let A := W (p := p) V
  let J := L (p := p) V K
  let a := compactSupportOpenStageRestriction A K
  let b := compactStageTrace (restrictCover P V) K
  let c := compactStageTrace P (openSupportImage A K)
  let d := transport (image_eq (p := p) V K)
  let e := compactSupportOpenStageRestriction V J
  let I := compactSupportCochainStageInclusion Q (TopCat.of V) J
  apply (cancel_mono I).mp
  change (a ≫ b) ≫ I = (c ≫ d ≫ e) ≫ I
  have ha : a ≫ compactSupportCochainStageInclusion Q (TopCat.of A) K =
      compactSupportCochainStageInclusion Q E (openSupportImage A K) ≫
        Functor.singularPullback Q A.inclusion' := compactSupportOpenStageRestriction_inclusion A K
  have he : e ≫ I = compactSupportCochainStageInclusion Q X (openSupportImage V J) ≫
      Functor.singularPullback Q V.inclusion' := compactSupportOpenStageRestriction_inclusion V J
  have hb : b ≫ I = compactSupportCochainStageInclusion Q (TopCat.of A) K ≫ trace (restrictCover P V) :=
    compactStageTrace_inclusion (restrictCover P V) K
  have hc : c ≫ compactSupportCochainStageInclusion Q X (amb (p := p) V K) =
      compactSupportCochainStageInclusion Q E (openSupportImage A K) ≫ trace P :=
    compactStageTrace_inclusion P (openSupportImage A K)
  have hd : d ≫ compactSupportCochainStageInclusion Q X (openSupportImage V J) =
      compactSupportCochainStageInclusion Q X (amb (p := p) V K) := transport_inclusion _
  calc
    (a ≫ b) ≫ I = (a ≫ compactSupportCochainStageInclusion Q (TopCat.of A) K) ≫
        trace (restrictCover P V) := by rw [Category.assoc, hb, Category.assoc]
    _ = compactSupportCochainStageInclusion Q E (openSupportImage A K) ≫ trace P ≫
        Functor.singularPullback Q V.inclusion' := by rw [ha, Category.assoc, ← trace_restrict P V]
    _ = (c ≫ compactSupportCochainStageInclusion Q X (amb (p := p) V K)) ≫
        Functor.singularPullback Q V.inclusion' := by rw [hc, Category.assoc]
    _ = _ := by
      symm
      rw [Category.assoc c, Category.assoc c, Category.assoc d, he, ← Category.assoc d, hd,
        ← Category.assoc c]

omit [T2Space E] in
@[reassoc]
private theorem trace_stage (K : Compacts E) (n : ℕ) :
    compactSupportCohomologyι Q E K n ≫ HomologicalComplex.homologyMap (compactTrace P) n =
      HomologicalComplex.homologyMap (compactStageTrace P K) n ≫
        compactSupportCohomologyι Q X (Compacts.map p p.hom.continuous K) n := by
  change HomologicalComplex.homologyMap (compactSupportCochainι Q E K) n ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (compactSupportCochainι Q X _) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, compactTrace_stage]

/-- Extension from an open commutes with the native finite-cover trace on
actual compactly supported Betti cohomology. -/
theorem trace_openExtension (n : ℕ) :
    compactSupportOpenExtension (W (p := p) V) n ≫ HomologicalComplex.homologyMap (compactTrace P) n =
      HomologicalComplex.homologyMap (compactTrace (restrictCover P V)) n ≫ compactSupportOpenExtension V n := by
  apply compactSupportedCohomology_hom_ext Q (TopCat.of (W (p := p) V)) n
  intro K
  let A := W (p := p) V
  let J := L (p := p) V K
  let a := compactSupportOpenStageIso A K n
  let e := compactSupportOpenStageIso V J n
  let b := HomologicalComplex.homologyMap (compactStageTrace (restrictCover P V) K) n
  let c := HomologicalComplex.homologyMap (compactStageTrace P (openSupportImage A K)) n
  let d := HomologicalComplex.homologyMap (transport (image_eq (p := p) V K)) n
  let B := compactSupportCohomologyι Q X (openSupportImage V J) n
  have hh := congrArg (fun m => HomologicalComplex.homologyMap m n) (stage_square P V K)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hh
  have hh' : a.hom ≫ b = c ≫ d ≫ e.hom := hh
  rw [compactSupportCohomologyι_openExtension_assoc,
    trace_stage P (openSupportImage A K) n, trace_stage_assoc (restrictCover P V) K n,
    compactSupportCohomologyι_openExtension]
  change a.inv ≫ c ≫ compactSupportCohomologyι Q X (amb (p := p) V K) n = b ≫ e.inv ≫ B
  rw [← transport_ι (image_eq (p := p) V K) n]
  calc
    _ = a.inv ≫ (c ≫ d ≫ e.hom) ≫ e.inv ≫ B := by
      simp only [Category.assoc, e.hom_inv_id_assoc]
      rfl
    _ = _ := by rw [← hh']; simp only [Category.assoc, a.inv_hom_id_assoc]

#print axioms trace_openExtension

end

end MumfordUpstream.FiniteCoverOpenCompactTrace
