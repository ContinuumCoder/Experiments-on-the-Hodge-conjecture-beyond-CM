import MumfordUpstream.MarkedWhitneyHypersurfaceFamily
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The proper family over its parameter open as a subset of the
ambient real manifold, with its two distinct marked sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily

noncomputable section

/-- The original cubic family embedded in the product with the full
complex parameter plane. -/
def cubicWitnessAmbientSet (q : CubicBranchParameter) (S : Set ℂ) : Set (ℂ × CompactAmbient) :=
  {z | z.1 ∈ S ∧ z.2 ∈ cubicAnalyticLocus
    (coefficients (branchLineFromWitness q z.1).rows (branchLineFromWitness q z.1).gamma)}

def cubicWitnessAmbientHomeomorph (q : CubicBranchParameter) (S : Set ℂ) :
    cubicWitnessLineTotal q S ≃ₜ cubicWitnessAmbientSet q S where
  toFun z := ⟨(z.val.1.val,z.val.2),z.val.1.property,z.property⟩
  invFun z := ⟨(⟨z.val.1,z.property.1⟩,z.val.2),z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

def cubicWitnessAmbientBase {q : CubicBranchParameter} {S : Set ℂ} (z : cubicWitnessAmbientSet q S) : S :=
  ⟨z.val.1,z.property.1⟩

def cubicWitnessAmbientProjectionMap (q : CubicBranchParameter) (S : Set ℂ) :
    TopCat.of (cubicWitnessAmbientSet q S) ⟶ TopCat.of S :=
  TopCat.ofHom ⟨cubicWitnessAmbientBase,(continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

theorem cubicWitnessAmbientBase_isProperMap {q : CubicBranchParameter} {S : Set ℂ}
    (h : IsProperMap (cubicWitnessLineProjection q S)) :
    IsProperMap (cubicWitnessAmbientBase (q := q) (S := S)) :=
  h.comp (cubicWitnessAmbientHomeomorph q S).symm.isProperMap

def cubicWitnessMark (q : CubicBranchParameter) {S : Set ℂ} (z : cubicWitnessAmbientSet q S) : Option (Fin 2) := by
  classical
  exact if h : ∃ j, sectionPoint q (cubicWitnessAmbientBase z) j = z.val.2 then some h.choose else none

theorem cubicWitnessMark_eq_none {q : CubicBranchParameter} {S : Set ℂ} (z : cubicWitnessAmbientSet q S) :
    cubicWitnessMark q z = none ↔ z.val.2 ∉ range (sectionPoint q (cubicWitnessAmbientBase z)) := by
  unfold cubicWitnessMark
  by_cases h : ∃ j, sectionPoint q (cubicWitnessAmbientBase z) j = z.val.2
  · rw [dite_eq_left h]
    exact iff_of_false (Option.some_ne_none _) (fun hn => hn h)
  · rw [dite_eq_right h]
    exact iff_of_true rfl h

theorem cubicWitnessMark_eq_some {q : CubicBranchParameter} {S : Set ℂ} (z : cubicWitnessAmbientSet q S)
    (j : Fin 2) (h : Function.Injective (sectionPoint q (cubicWitnessAmbientBase z))) :
    cubicWitnessMark q z = some j ↔ sectionPoint q (cubicWitnessAmbientBase z) j = z.val.2 := by
  unfold cubicWitnessMark
  split_ifs with h₀
  · constructor
    · intro he
      rw [← Option.some.inj he]
      exact h₀.choose_spec
    · intro he
      exact congrArg some (h (h₀.choose_spec.trans he.symm))
  · exact iff_of_false (by decide) (fun he => h₀ ⟨j,he⟩)

theorem cubicWitnessMark_eq_point {q : CubicBranchParameter} {S : Set ℂ}
    (x y : cubicWitnessAmbientSet q S) (hm : cubicWitnessMark q x = cubicWitnessMark q y)
    (hn : cubicWitnessMark q x ≠ none) (hb : x.val.1 = y.val.1) : x = y := by
  unfold cubicWitnessMark at hm hn
  by_cases hx : ∃ j, sectionPoint q (cubicWitnessAmbientBase x) j = x.val.2
  · by_cases hy : ∃ j, sectionPoint q (cubicWitnessAmbientBase y) j = y.val.2
    · rw [dite_eq_left hx,dite_eq_left hy] at hm
      have hj := Option.some.inj hm
      have hB : cubicWitnessAmbientBase x = cubicWitnessAmbientBase y := Subtype.ext hb
      have hx' := hx.choose_spec
      have hH := hy.choose_spec
      rw [hj,hB,hH] at hx'
      exact Subtype.ext (Prod.ext hb hx'.symm)
    · rw [dite_eq_left hx,dite_eq_right hy] at hm
      cases hm
  · exact (hn (dite_eq_right hx)).elim

#print axioms cubicWitnessAmbientHomeomorph
#print axioms cubicWitnessAmbientBase_isProperMap
#print axioms cubicWitnessMark_eq_point

end
end MumfordUpstream.CubicAmbientTopology
