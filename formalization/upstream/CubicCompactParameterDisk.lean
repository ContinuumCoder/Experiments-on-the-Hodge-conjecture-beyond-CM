import MumfordUpstream.CubicWitnessAmbientSet

/-! Over a closed parameter disk contained in the certified open,
the actual family and the traces of its marked sections are compact. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Metric
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily

noncomputable section

variable {S : Set ℂ} (q : CubicBranchParameter) (s : S) (r : ℝ)

def cubicParameterDisk : Set S :=
  Subtype.val ⁻¹' closedBall s.val r

theorem cubicParameterDisk_compact (hr : closedBall s.val r ⊆ S) :
    IsCompact (cubicParameterDisk s r) := by
  letI : CompactSpace (closedBall s.val r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let j (t : closedBall s.val r) : S := ⟨t.val,hr t.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hImage : range j = cubicParameterDisk s r := by
    ext t
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro ht
      exact ⟨⟨t.val,ht⟩,rfl⟩
  exact hImage ▸ isCompact_range hj

def cubicAmbientDisk : Set (ℂ × CompactAmbient) :=
  cubicWitnessAmbientSet q S ∩ Prod.fst ⁻¹' closedBall s.val r

theorem cubicAmbientDisk_compact (hr : closedBall s.val r ⊆ S)
    (hp : IsProperMap (cubicWitnessAmbientBase (q := q) (S := S))) :
    IsCompact (cubicAmbientDisk q s r) := by
  have h := (hp.isCompact_preimage (cubicParameterDisk_compact s r hr)).image
    (continuous_subtype_val : Continuous (Subtype.val : cubicWitnessAmbientSet q S → ℂ × CompactAmbient))
  have hEq : (Subtype.val : cubicWitnessAmbientSet q S → ℂ × CompactAmbient) ''
      (cubicWitnessAmbientBase ⁻¹' cubicParameterDisk s r) = cubicAmbientDisk q s r := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · intro hz
      exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
  rwa [hEq] at h

def cubicMarkedTraceDisk (j : Fin 2) : Set (ℂ × CompactAmbient) :=
  (fun t : S => (t.val,sectionPoint q t j)) '' cubicParameterDisk s r

theorem cubicMarkedTraceDisk_compact (j : Fin 2) (hr : closedBall s.val r ⊆ S)
    (h : Continuous (fun t : S => sectionPoint q t j)) :
    IsCompact (cubicMarkedTraceDisk q s r j) :=
  (cubicParameterDisk_compact s r hr).image (continuous_subtype_val.prodMk h)

theorem cubicWitnessMark_eq_none_iff_outside_traces (z : cubicWitnessAmbientSet q S)
    (hz : z.val.1 ∈ closedBall s.val r) :
    cubicWitnessMark q z = none ↔ z.val ∉ ⋃ j, cubicMarkedTraceDisk q s r j := by
  rw [cubicWitnessMark_eq_none]
  constructor
  · intro h h'
    obtain ⟨j,t,_,ht⟩ := mem_iUnion.mp h'
    have hT : t = cubicWitnessAmbientBase z := Subtype.ext (congrArg Prod.fst ht)
    exact h ⟨j,by simpa only [hT] using congrArg Prod.snd ht⟩
  · intro h h'
    obtain ⟨j,hj⟩ := h'
    apply h
    exact mem_iUnion_of_mem j ⟨cubicWitnessAmbientBase z,hz,Prod.ext rfl hj⟩

#print axioms cubicAmbientDisk_compact
#print axioms cubicMarkedTraceDisk_compact
#print axioms cubicWitnessMark_eq_none_iff_outside_traces

end
end MumfordUpstream.CubicAmbientTopology
