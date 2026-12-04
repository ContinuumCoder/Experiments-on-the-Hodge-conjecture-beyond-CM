import MumfordUpstream.RelativeSupportPullback
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
import OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

/-! # Proper pullback and open extension of compactly supported classes -/

namespace MumfordUpstream.CompactSupportOpenProper

open CategoryTheory Limits TopologicalSpace Set
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (V : Opens Y)

private abbrev U := (Opens.map f).obj V
private abbrev g := inverseImageOpenMap f V

private theorem restrictedMap_comm : (U f V).inclusion' ≫ f = g f V ≫ V.inclusion' := by
  apply TopCat.hom_ext
  rfl

variable (hf : IsProperMap f) (hg : IsProperMap (g f V))

private abbrev kAmb (K : Compacts V) := properCompactPreimage f hf (openSupportImage V K)
private abbrev kOpen (K : Compacts V) := properCompactPreimage (g f V) hg K
private abbrev kImg (K : Compacts V) := openSupportImage (U f V) (kOpen f V hg K)

private theorem support_image_preimage (K : Compacts V) : kAmb f V hf K = kImg f V hg K := by
  apply Compacts.ext
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    let x' : U f V := ⟨x, show f x ∈ V from hxy ▸ y.property⟩
    have h : g f V x' = y := Subtype.ext hxy.symm
    exact ⟨x', show g f V x' ∈ (K : Set V) from h.symm ▸ hy, rfl⟩
  · rintro ⟨x', hx', rfl⟩
    exact ⟨g f V x', hx', rfl⟩

private def cochainStageTransport {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) :
    compactSupportCochainStage Q Z K ⟶ compactSupportCochainStage Q Z L :=
  eqToHom (congrArg (compactSupportCochainStage Q Z) h)

private theorem cochainStageTransport_inclusion {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) :
    cochainStageTransport h ≫ compactSupportCochainStageInclusion Q Z L =
      compactSupportCochainStageInclusion Q Z K := by
  subst L
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

private theorem cochainStageTransport_cohomologyι {Z : TopCat.{0}} {K L : Compacts Z} (h : K = L) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainStageTransport h) n ≫ compactSupportCohomologyι Q Z L n =
      compactSupportCohomologyι Q Z K n := by
  subst L
  change HomologicalComplex.homologyMap (𝟙 _) n ≫ _ = _
  rw [HomologicalComplex.homologyMap_id, Category.id_comp]

private theorem compactStage_square (K : Compacts V) :
    compactSupportProperStagePullback Q f hf (openSupportImage V K) ≫
      cochainStageTransport (support_image_preimage f V hf hg K) ≫
      compactSupportOpenStageRestriction (U f V) (kOpen f V hg K) =
    compactSupportOpenStageRestriction V K ≫ compactSupportProperStagePullback Q (g f V) hg K := by
  let W := U f V
  let L := kOpen f V hg K
  let b := compactSupportCochainStageInclusion Q (TopCat.of W) L
  let s := cochainStageTransport (support_image_preimage f V hf hg K)
  let r := compactSupportOpenStageRestriction W L
  let r' := compactSupportOpenStageRestriction V K
  let p := compactSupportProperStagePullback Q f hf (openSupportImage V K)
  let q := compactSupportProperStagePullback Q (g f V) hg K
  let a := compactSupportCochainStageInclusion Q X (kAmb f V hf K)
  let a' := compactSupportCochainStageInclusion Q X (kImg f V hg K)
  let c := compactSupportCochainStageInclusion Q Y (openSupportImage V K)
  let d := compactSupportCochainStageInclusion Q (TopCat.of V) K
  have hr : r ≫ b = a' ≫ Functor.singularPullback Q W.inclusion' := compactSupportOpenStageRestriction_inclusion W L
  have hq : q ≫ b = d ≫ Functor.singularPullback Q (g f V) := compactSupportProperStagePullback_inclusion Q (g f V) hg K
  have hp : p ≫ a = c ≫ Functor.singularPullback Q f := compactSupportProperStagePullback_inclusion Q f hf (openSupportImage V K)
  have hr' : r' ≫ d = c ≫ Functor.singularPullback Q V.inclusion' := compactSupportOpenStageRestriction_inclusion V K
  have hs : s ≫ a' = a := cochainStageTransport_inclusion _
  apply (cancel_mono b).mp
  change (p ≫ s ≫ r) ≫ b = (r' ≫ q) ≫ b
  calc
    _ = (p ≫ a) ≫ Functor.singularPullback Q W.inclusion' := by
      rw [Category.assoc p, Category.assoc s, hr, ← Category.assoc s, hs, ← Category.assoc p]
    _ = c ≫ Functor.singularPullback Q (W.inclusion' ≫ f) := by
      rw [hp, Category.assoc, ← Functor.singularPullback_comp]
    _ = c ≫ Functor.singularPullback Q (g f V ≫ V.inclusion') := by rw [restrictedMap_comm]
    _ = _ := by rw [Functor.singularPullback_comp, ← Category.assoc, ← hr', Category.assoc, ← hq, ← Category.assoc]

/-- Proper pullback commutes with extension from an open, for the actual
compactly supported cohomology and its fixed-support excision maps. -/
theorem compactSupportOpenExtension_properPullback [T2Space X] [T2Space Y] (n : ℕ) :
    compactSupportOpenExtension V n ≫ compactSupportedCohomologyProperPullback Q f hf n =
      compactSupportedCohomologyProperPullback Q (g f V) hg n ≫ compactSupportOpenExtension (U f V) n := by
  apply compactSupportedCohomology_hom_ext Q (TopCat.of V) n
  intro K
  simp only [compactSupportCohomologyι_openExtension_assoc,
    compactSupportCohomologyι_properPullback, compactSupportCohomologyι_properPullback_assoc,
    compactSupportCohomologyι_openExtension]
  let E := compactSupportOpenStageIso V K n
  let W := U f V
  let L := kOpen f V hg K
  let E' := compactSupportOpenStageIso W L n
  let p := compactSupportProperStageCohomologyPullback Q f hf (openSupportImage V K) n
  let q := compactSupportProperStageCohomologyPullback Q (g f V) hg K n
  let hK := support_image_preimage f V hf hg K
  let s := HomologicalComplex.homologyMap (cochainStageTransport hK) n
  let a := compactSupportCohomologyι Q X (kAmb f V hf K) n
  let b := compactSupportCohomologyι Q X (kImg f V hg K) n
  have hi : s ≫ b = a := cochainStageTransport_cohomologyι hK n
  have hs : p ≫ s ≫ E'.hom = E.hom ≫ q := by
    have h := congrArg (fun m => HomologicalComplex.homologyMap m n) (compactStage_square f V hf hg K)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp] at h
    exact h
  change E.inv ≫ p ≫ a = q ≫ E'.inv ≫ b
  calc
    _ = E.inv ≫ p ≫ s ≫ b := by rw [hi]
    _ = E.inv ≫ (p ≫ s ≫ E'.hom) ≫ E'.inv ≫ b := by
      simp only [Category.assoc, E'.hom_inv_id_assoc]
    _ = _ := by rw [hs]; simp only [Category.assoc, E.inv_hom_id_assoc]

#print axioms compactSupportOpenExtension_properPullback

end

end MumfordUpstream.CompactSupportOpenProper
