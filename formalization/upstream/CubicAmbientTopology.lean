import MumfordUpstream.CubicProjectiveTopology
import Mumford.DerivedOpenSupport

/-! # The compact ambient projective bundle and its cubic complement

The ambient space uses the same coordinate transition as the compact
cubic witness. The two closed projective zero loci descend to a closed
embedding of that witness. Its open complement is the input to the
derived cohomology support sequence.
-/

namespace MumfordUpstream.CubicAmbientTopology

open Set Topology CategoryTheory TopologicalSpace
open MumfordUpstream.CubicProjectiveTopology
open Mumford.DerivedOpenSupport

noncomputable section

private def overlapInclusion (p : OverlapAmbient) : Ambient := (p.1.val, p.2)

private theorem overlapInclusion_injective : Function.Injective overlapInclusion := by
  rintro ⟨h, x⟩ ⟨k, y⟩ e
  change (h.val, x) = (k.val, y) at e
  exact Prod.ext (Subtype.ext (congrArg (fun p : Ambient => p.1) e))
    (congrArg (fun p : Ambient => p.2) e)

private theorem overlapInclusion_isOpenEmbedding : IsOpenEmbedding overlapInclusion := by
  let S : Set ℂ := {h | h ≠ 0}
  have ho : IsOpen S := isClosed_singleton.isOpen_compl
  exact ho.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

private def cross (p q : Ambient) : Prop :=
  ∃ r : OverlapAmbient, overlapInclusion r = p ∧ overlapInclusion (overlapTransition r) = q

private def ambientRel : Ambient ⊕ Ambient → Ambient ⊕ Ambient → Prop
  | .inl p, .inl q => p = q
  | .inr p, .inr q => p = q
  | .inl p, .inr q => cross p q
  | .inr q, .inl p => cross p q

private theorem ambientRel_equivalence : Equivalence ambientRel := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | p) <;> rfl
  · rintro (p | p) (q | q) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · rintro (p | p) (q | q) (r | r) h₁ h₂
    · exact h₁.trans h₂
    · exact h₁ ▸ h₂
    · obtain ⟨a, ha, hqa⟩ := (show cross p q from h₁)
      obtain ⟨b, hb, hqb⟩ := (show cross r q from h₂)
      have hab := overlapTransition_involutive.injective (overlapInclusion_injective (hqa.trans hqb.symm))
      exact ha.symm.trans ((congrArg overlapInclusion hab).trans hb)
    · exact h₂.symm ▸ h₁
    · exact h₂.symm ▸ h₁
    · obtain ⟨a, hqa, ha⟩ := (show cross q p from h₁)
      obtain ⟨b, hqb, hb⟩ := (show cross q r from h₂)
      have hab := overlapInclusion_injective (hqa.trans hqb.symm)
      exact ha.symm.trans ((congrArg (overlapInclusion ∘ overlapTransition) hab).trans hb)
    · exact h₁ ▸ h₂
    · exact h₁.trans h₂

private def ambientSetoid : Setoid (Ambient ⊕ Ambient) := ⟨ambientRel, ambientRel_equivalence⟩

abbrev ambientPointRelation := ambientRel
abbrev ambientPointSetoid := ambientSetoid

local instance : Setoid (Ambient ⊕ Ambient) := ambientSetoid

/-- The analytic projective bundle obtained from the two ambient charts. -/
abbrev CompactAmbient := Quotient ambientSetoid

private abbrev ambientQuotient : (Ambient ⊕ Ambient) → CompactAmbient := Quotient.mk'

def finiteAmbientInclusion (p : Ambient) : CompactAmbient := ambientQuotient (.inl p)

def infinityAmbientInclusion (p : Ambient) : CompactAmbient := ambientQuotient (.inr p)

theorem finiteAmbientInclusion_injective : Function.Injective finiteAmbientInclusion :=
  fun _ _ h => Quotient.exact h

theorem infinityAmbientInclusion_injective : Function.Injective infinityAmbientInclusion :=
  fun _ _ h => Quotient.exact h

private theorem ambientInclusions_eq_iff (p q : Ambient) :
    finiteAmbientInclusion p = infinityAmbientInclusion q ↔ cross p q := by
  refine ⟨Quotient.exact, fun h => ?_⟩
  exact Quotient.sound (show ambientRel (.inl p) (.inr q) from h)

/-- Equality between the two base charts is given by the specified gluing map. -/
theorem ambientOverlap_of_eq {p q : Ambient} (h : finiteAmbientInclusion p = infinityAmbientInclusion q) :
    ∃ r : OverlapAmbient, (r.1.val, r.2) = p ∧ ((overlapTransition r).1.val, (overlapTransition r).2) = q :=
  (ambientInclusions_eq_iff p q).mp h

theorem continuous_finiteAmbientInclusion : Continuous finiteAmbientInclusion := by
  exact continuous_quotient_mk'.comp continuous_inl

theorem continuous_infinityAmbientInclusion : Continuous infinityAmbientInclusion := by
  exact continuous_quotient_mk'.comp continuous_inr

theorem finiteAmbientInclusion_isOpenEmbedding : IsOpenEmbedding finiteAmbientInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_finiteAmbientInclusion
    finiteAmbientInclusion_injective
  intro U hU
  have hex : infinityAmbientInclusion ⁻¹' (finiteAmbientInclusion '' U) =
      overlapInclusion '' (overlapAmbientHomeomorphism '' (overlapInclusion ⁻¹' U)) := by
    ext q
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨r, hr, hq⟩ := (ambientInclusions_eq_iff p q).mp he
      exact ⟨overlapAmbientHomeomorphism r, ⟨r, by change overlapInclusion r ∈ U; rwa [hr], rfl⟩, hq⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hq⟩
      exact ⟨overlapInclusion r, hr, (ambientInclusions_eq_iff _ _).mpr ⟨r, rfl, hq⟩⟩
  apply (show IsQuotientMap ambientQuotient from isQuotientMap_quotient_mk').isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (finiteAmbientInclusion ⁻¹' (finiteAmbientInclusion '' U)) ∧
    IsOpen (infinityAmbientInclusion ⁻¹' (finiteAmbientInclusion '' U))
  rw [preimage_image_eq U finiteAmbientInclusion_injective, hex]
  exact ⟨hU, overlapInclusion_isOpenEmbedding.isOpenMap _
    (overlapAmbientHomeomorphism.isOpenMap _ (hU.preimage overlapInclusion_isOpenEmbedding.continuous))⟩

theorem infinityAmbientInclusion_isOpenEmbedding : IsOpenEmbedding infinityAmbientInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_infinityAmbientInclusion
    infinityAmbientInclusion_injective
  intro U hU
  have hex : finiteAmbientInclusion ⁻¹' (infinityAmbientInclusion '' U) =
      overlapInclusion '' (overlapAmbientHomeomorphism.symm '' (overlapInclusion ⁻¹' U)) := by
    ext p
    constructor
    · rintro ⟨q, hq, he⟩
      obtain ⟨r, hp, hr⟩ := (ambientInclusions_eq_iff p q).mp he.symm
      have hu : overlapAmbientHomeomorphism r ∈ overlapInclusion ⁻¹' U := by
        change overlapInclusion (overlapTransition r) ∈ U
        rwa [hr]
      exact ⟨r, ⟨overlapAmbientHomeomorphism r, hu, overlapAmbientHomeomorphism.symm_apply_apply r⟩, hp⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hp⟩
      refine ⟨overlapInclusion r, hr, ((ambientInclusions_eq_iff _ _).mpr ?_).symm⟩
      exact ⟨overlapAmbientHomeomorphism.symm r, hp,
        congrArg overlapInclusion (overlapAmbientHomeomorphism.apply_symm_apply r)⟩
  apply (show IsQuotientMap ambientQuotient from isQuotientMap_quotient_mk').isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (finiteAmbientInclusion ⁻¹' (infinityAmbientInclusion '' U)) ∧
    IsOpen (infinityAmbientInclusion ⁻¹' (infinityAmbientInclusion '' U))
  rw [hex, preimage_image_eq U infinityAmbientInclusion_injective]
  exact ⟨overlapInclusion_isOpenEmbedding.isOpenMap _
    (overlapAmbientHomeomorphism.symm.isOpenMap _ (hU.preimage overlapInclusion_isOpenEmbedding.continuous)), hU⟩

private def smallBase : Set Ambient := {p | ‖p.1‖ ≤ 1}

private theorem compact_smallBase : IsCompact smallBase := by
  have h : smallBase = Metric.closedBall (0 : ℂ) 1 ×ˢ (univ : Set ProjectiveFibre) := by
    ext p
    simp [smallBase, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (isCompact_closedBall _ _).prod isCompact_univ

private theorem smallBase_cover : finiteAmbientInclusion '' smallBase ∪ infinityAmbientInclusion '' smallBase =
    (univ : Set CompactAmbient) := by
  apply eq_univ_of_forall
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with p | p
    · by_cases hp : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨p, hp, rfl⟩
      · have hp₀ : p.1 ≠ 0 := by intro h; simp [h] at hp
        let r : OverlapAmbient := (⟨p.1, hp₀⟩, p.2)
        have hr : overlapInclusion (overlapTransition r) ∈ smallBase := by
          change ‖p.1⁻¹‖ ≤ 1
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hp))
        exact Or.inr ⟨_, hr, ((ambientInclusions_eq_iff _ _).mpr ⟨r, rfl, rfl⟩).symm⟩
    · by_cases hp : ‖p.1‖ ≤ 1
      · exact Or.inr ⟨p, hp, rfl⟩
      · have hp₀ : p.1 ≠ 0 := by intro h; simp [h] at hp
        let r : OverlapAmbient := (⟨p.1, hp₀⟩, p.2)
        have hr : overlapInclusion (overlapTransition r) ∈ smallBase := by
          change ‖p.1⁻¹‖ ≤ 1
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hp))
        refine Or.inl ⟨_, hr, (ambientInclusions_eq_iff _ _).mpr ⟨overlapTransition r, rfl, ?_⟩⟩
        exact congrArg overlapInclusion (overlapTransition_involutive r)

theorem compactAmbient_compactSpace : CompactSpace CompactAmbient := by
  apply isCompact_univ_iff.mp
  rw [← smallBase_cover]
  exact (compact_smallBase.image continuous_finiteAmbientInclusion).union
    (compact_smallBase.image continuous_infinityAmbientInclusion)

/-- Restriction of the ambient transition is precisely the witness transition. -/
private theorem witnessInclusions_eq_iff (p : FiniteChart) (q : InfinityChart) :
    finiteChartInclusion p = infinityChartInclusion q ↔ cross p.val q.val := by
  rw [finiteChartInclusion_eq_infinityChartInclusion_iff]
  constructor
  · rintro ⟨r, hp, hq⟩
    exact ⟨r.val, congrArg Subtype.val hp, congrArg Subtype.val hq⟩
  · rintro ⟨r, hp, hq⟩
    have h : overlapInclusion r ∈ finiteProjectiveLocus := hp ▸ p.property
    refine ⟨⟨r, h⟩, Subtype.ext hp, Subtype.ext hq⟩

private def toAmbientOnCharts : FiniteChart ⊕ InfinityChart → CompactAmbient :=
  Sum.elim (finiteAmbientInclusion ∘ Subtype.val) (infinityAmbientInclusion ∘ Subtype.val)

/-- The actual compact cubic mapped to its ambient projective bundle. -/
def witnessInclusion : CompactWitness → CompactAmbient := by
  apply Quotient.lift toAmbientOnCharts
  rintro (p | p) (q | q) h
  · change p = q at h
    rw [h]
  · exact (ambientInclusions_eq_iff _ _).2 ((witnessInclusions_eq_iff _ _).1 (Quotient.sound h))
  · exact ((ambientInclusions_eq_iff _ _).2 ((witnessInclusions_eq_iff _ _).1 (Quotient.sound h).symm)).symm
  · change p = q at h
    rw [h]

@[simp] theorem witnessInclusion_finite (p : FiniteChart) :
    witnessInclusion (finiteChartInclusion p) = finiteAmbientInclusion p.val := rfl

@[simp] theorem witnessInclusion_infinity (p : InfinityChart) :
    witnessInclusion (infinityChartInclusion p) = infinityAmbientInclusion p.val := rfl

theorem witnessInclusion_injective : Function.Injective witnessInclusion := by
  intro a b e
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      rcases a with p | p <;> rcases b with q | q
      · have h := finiteAmbientInclusion_injective e
        exact congrArg finiteChartInclusion (Subtype.ext h)
      · exact (witnessInclusions_eq_iff _ _).2 ((ambientInclusions_eq_iff _ _).1 e)
      · exact ((witnessInclusions_eq_iff _ _).2 ((ambientInclusions_eq_iff _ _).1 e.symm)).symm
      · have h := infinityAmbientInclusion_injective e
        exact congrArg infinityChartInclusion (Subtype.ext h)

theorem continuous_witnessInclusion : Continuous witnessInclusion := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (continuous_finiteAmbientInclusion.comp continuous_subtype_val).sumElim
    (continuous_infinityAmbientInclusion.comp continuous_subtype_val)

theorem finite_chart_of_ambient_eq {p : Ambient} {a : CompactWitness}
    (h : witnessInclusion a = finiteAmbientInclusion p) :
    ∃ x : FiniteChart, x.val = p ∧ finiteChartInclusion x = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with q | q
    · exact ⟨q, finiteAmbientInclusion_injective h, rfl⟩
    · obtain ⟨r, hp, hq⟩ := (ambientInclusions_eq_iff _ _).1 h.symm
      have hq' : overlapInclusion (overlapTransition r) ∈ infinityProjectiveLocus := hq ▸ q.property
      have hmem : overlapInclusion r ∈ finiteProjectiveLocus :=
        (overlap_mem_iff r).mpr hq'
      let x : FiniteChart := ⟨overlapInclusion r, hmem⟩
      exact ⟨x, hp, (witnessInclusions_eq_iff _ _).2 ⟨r, rfl, hq⟩⟩

theorem infinity_chart_of_ambient_eq {p : Ambient} {a : CompactWitness}
    (h : witnessInclusion a = infinityAmbientInclusion p) :
    ∃ x : InfinityChart, x.val = p ∧ infinityChartInclusion x = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with q | q
    · obtain ⟨r, hq, hp⟩ := (ambientInclusions_eq_iff _ _).1 h
      have hq' : overlapInclusion r ∈ finiteProjectiveLocus := hq ▸ q.property
      have hmem : overlapInclusion (overlapTransition r) ∈ infinityProjectiveLocus :=
        (overlap_mem_iff r).mp hq'
      let x : InfinityChart := ⟨overlapInclusion (overlapTransition r), hmem⟩
      exact ⟨x, hp, ((witnessInclusions_eq_iff _ _).2 ⟨r, hq, rfl⟩).symm⟩
    · exact ⟨q, infinityAmbientInclusion_injective h, rfl⟩

theorem witnessInclusion_isClosedMap : IsClosedMap witnessInclusion := by
  intro S hS
  apply (show IsQuotientMap ambientQuotient from isQuotientMap_quotient_mk').isCoinducing.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  change IsClosed (finiteAmbientInclusion ⁻¹' (witnessInclusion '' S)) ∧
    IsClosed (infinityAmbientInclusion ⁻¹' (witnessInclusion '' S))
  have hf : finiteAmbientInclusion ⁻¹' (witnessInclusion '' S) = Subtype.val '' (finiteChartInclusion ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨x, hx, hax⟩ := finite_chart_of_ambient_eq he
      exact ⟨x, show finiteChartInclusion x ∈ S from hax ▸ ha, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨finiteChartInclusion x, hx, rfl⟩
  have hi : infinityAmbientInclusion ⁻¹' (witnessInclusion '' S) = Subtype.val '' (infinityChartInclusion ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨x, hx, hax⟩ := infinity_chart_of_ambient_eq he
      exact ⟨x, show infinityChartInclusion x ∈ S from hax ▸ ha, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨infinityChartInclusion x, hx, rfl⟩
  rw [hf, hi]
  exact ⟨isClosed_finiteProjectiveLocus.isClosedEmbedding_subtypeVal.isClosedMap _
    (hS.preimage continuous_finiteChartInclusion),
    isClosed_infinityProjectiveLocus.isClosedEmbedding_subtypeVal.isClosedMap _
    (hS.preimage continuous_infinityChartInclusion)⟩

theorem witnessInclusion_isClosedEmbedding : IsClosedEmbedding witnessInclusion :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_witnessInclusion
    witnessInclusion_injective witnessInclusion_isClosedMap

abbrev ambientTop : TopCat.{0} := TopCat.of CompactAmbient

/-- The open chart over the affine coordinate `h` on the base. -/
def finiteAmbientOpen : Opens ambientTop :=
  ⟨range finiteAmbientInclusion, finiteAmbientInclusion_isOpenEmbedding.isOpen_range⟩

/-- The open chart over the affine coordinate `k = 1/h` on the base. -/
def infinityAmbientOpen : Opens ambientTop :=
  ⟨range infinityAmbientInclusion, infinityAmbientInclusion_isOpenEmbedding.isOpen_range⟩

theorem ambientOpenCover : finiteAmbientOpen ⊔ infinityAmbientOpen = ⊤ := by
  ext a
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with p | p
    · exact iff_true_intro (Or.inl ⟨p, rfl⟩)
    · exact iff_true_intro (Or.inr ⟨p, rfl⟩)

def finiteAmbientChart : Ambient ≃ₜ finiteAmbientOpen :=
  finiteAmbientInclusion_isOpenEmbedding.isEmbedding.toHomeomorph

def infinityAmbientChart : Ambient ≃ₜ infinityAmbientOpen :=
  infinityAmbientInclusion_isOpenEmbedding.isEmbedding.toHomeomorph

private theorem finiteOverlap_range :
    range (finiteAmbientInclusion ∘ overlapInclusion) = (↑(finiteAmbientOpen ⊓ infinityAmbientOpen) : Set ambientTop) := by
  ext a
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨overlapInclusion p, rfl⟩, ⟨overlapInclusion (overlapTransition p),
      ((ambientInclusions_eq_iff _ _).mpr ⟨p, rfl, rfl⟩).symm⟩⟩
  · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    obtain ⟨r, hr, _⟩ := (ambientInclusions_eq_iff p q).mp hq.symm
    exact ⟨r, congrArg finiteAmbientInclusion hr⟩

/-- In finite coordinates the overlap is the product of the punctured
base line and the projective fibre. -/
def ambientOverlapChart : OverlapAmbient ≃ₜ (finiteAmbientOpen ⊓ infinityAmbientOpen : Opens ambientTop) :=
  ((finiteAmbientInclusion_isOpenEmbedding.comp overlapInclusion_isOpenEmbedding).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr finiteOverlap_range)

theorem ambientOverlapChart_finite (p : OverlapAmbient) :
    (ambientOverlapChart p : ambientTop) = (finiteAmbientChart (p.1.val, p.2) : ambientTop) := rfl

theorem ambientOverlapChart_infinity (p : OverlapAmbient) : (ambientOverlapChart p : ambientTop) =
    (infinityAmbientChart ((overlapTransition p).1.val, (overlapTransition p).2) : ambientTop) :=
  (ambientInclusions_eq_iff _ _).mpr ⟨p, rfl, rfl⟩

/-- The actual open complement of the cubic in its ambient projective bundle. -/
def ambientComplement : Opens ambientTop :=
  ⟨(range witnessInclusion)ᶜ, witnessInclusion_isClosedEmbedding.isClosed_range.isOpen_compl⟩

def ambientComplementInclusion : (Opens.toTopCat ambientTop).obj ambientComplement ⟶ ambientTop :=
  ambientComplement.inclusion'

theorem ambientComplementInclusion_isOpenEmbedding : IsOpenEmbedding ambientComplementInclusion :=
  ambientComplement.isOpenEmbedding

private def signOnChart (p : Ambient) : Ambient := (p.1, projectiveSign p.2)

private theorem signOnChart_cross {p q : Ambient} (h : cross p q) : cross (signOnChart p) (signOnChart q) := by
  obtain ⟨r, hp, hq⟩ := h
  let r' : OverlapAmbient := (r.1, projectiveSign r.2)
  refine ⟨r', congrArg signOnChart hp, ?_⟩
  have he : overlapInclusion (overlapTransition r') = signOnChart (overlapInclusion (overlapTransition r)) :=
    Prod.ext rfl (projectiveSign_overlap r)
  exact he.trans (congrArg signOnChart hq)

private def ambientSign : CompactAmbient → CompactAmbient :=
  Quotient.map (Sum.map signOnChart signOnChart) (by
    rintro (p | p) (q | q) h
    · exact congrArg signOnChart h
    · exact signOnChart_cross h
    · exact signOnChart_cross h
    · exact congrArg signOnChart h)

private theorem ambientSign_involutive : Function.Involutive ambientSign := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with p | p
    · exact congrArg finiteAmbientInclusion (Prod.ext rfl (projectiveSign_involutive p.2))
    · exact congrArg infinityAmbientInclusion (Prod.ext rfl (projectiveSign_involutive p.2))

private theorem continuous_ambientSign : Continuous ambientSign := by
  apply (show IsQuotientMap ambientQuotient from isQuotientMap_quotient_mk').continuous_iff.mpr
  have h : Continuous signOnChart := continuous_fst.prodMk (continuous_projectiveSign.comp continuous_snd)
  exact continuous_quotient_mk'.comp (h.sumMap h)

/-- The sign of the covering coordinate acts on the whole projective bundle. -/
def ambientSignHomeomorphism : CompactAmbient ≃ₜ CompactAmbient where
  toFun := ambientSign
  invFun := ambientSign
  left_inv := ambientSign_involutive
  right_inv := ambientSign_involutive
  continuous_toFun := continuous_ambientSign
  continuous_invFun := continuous_ambientSign

theorem witnessInclusion_equivariant (w : CompactWitness) :
    witnessInclusion (compactWitnessInvolution w) = ambientSignHomeomorphism (witnessInclusion w) := by
  induction w using Quotient.inductionOn with
  | _ w => rcases w with p | p <;> rfl

def ambientComplementSignHomeomorphism : ambientComplement ≃ₜ ambientComplement :=
  ambientSignHomeomorphism.subtype fun a => by
    change a ∉ range witnessInclusion ↔ ambientSignHomeomorphism a ∉ range witnessInclusion
    apply not_congr
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨compactWitnessInvolution w, witnessInclusion_equivariant w⟩
    · rintro ⟨w, h⟩
      refine ⟨compactWitnessInvolution w, (witnessInclusion_equivariant w).trans ?_⟩
      rw [h]
      exact ambientSign_involutive a

theorem ambientComplementInclusion_equivariant :
    (TopCat.isoOfHomeo ambientComplementSignHomeomorphism).hom ≫ ambientComplementInclusion =
      ambientComplementInclusion ≫ (TopCat.isoOfHomeo ambientSignHomeomorphism).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

def witnessCohomologyWithSupport (n : ℤ) : ModuleCat.{0} ℚ :=
  rationalCohomologyWithSupport ambientComplementInclusion ambientComplementInclusion_isOpenEmbedding n

def witnessSupportHypercohomologyIso (n : ℤ) :
    (Mumford.DeligneIntersectionComplex.rationalHypercohomology ambientTop n).obj
      (rationalSupportSheafComplex ambientComplementInclusion) ≅ witnessCohomologyWithSupport n :=
  supportHypercohomologyIso ambientComplementInclusion ambientComplementInclusion_isOpenEmbedding n

theorem witnessSupportSequence_exact (n : ℤ) :
    (supportLongExactSegment ambientComplementInclusion ambientComplementInclusion_isOpenEmbedding n).Exact :=
  supportLongExactSegment_exact _ _ n

#print axioms witnessInclusion_isClosedEmbedding
#print axioms compactAmbient_compactSpace
#print axioms ambientComplementInclusion_equivariant
#print axioms witnessSupportHypercohomologyIso
#print axioms witnessSupportSequence_exact

end

end MumfordUpstream.CubicAmbientTopology
