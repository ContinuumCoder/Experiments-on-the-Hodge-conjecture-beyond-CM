import MumfordUpstream.CubicWitnessLineTopologicalTransport

/-! Restrict a stratified product chart to any fibre of its projection. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory Filter Set Topology TopologicalSpace
open Mumford.FiberBettiStalk Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The product conclusion of Thom's first isotopy lemma, recording the
open stratum of the actual total space. -/
structure StratifiedProductChart {X S : TopCat.{0}} (f : X ⟶ S) (R : Set X)
    (s : S) (V : Opens S) where
  homeomorph : (V × fiberSpace f s) ≃ₜ ↥(f ⁻¹' (V : Set S))
  projection (y : V × fiberSpace f s) : f (homeomorph y).val = y.1.val
  regular (y : V × fiberSpace f s) : (homeomorph y).val ∈ R ↔ y.2.val ∈ R

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {s : S} {V : Opens S}

variable (C : StratifiedProductChart f R s V)

private def embedFibre {t : S} (ht : t ∈ V) (x : fiberSpace f t) : ↥(f ⁻¹' (V : Set S)) :=
  ⟨x.val,Eq.mpr (congrArg (fun y : S => y ∈ V) x.property) ht⟩

private theorem continuous_embedFibre {t : S} (ht : t ∈ V) :
    Continuous (embedFibre (f := f) ht) := continuous_subtype_val.subtype_mk _

/-- A base-preserving product restricts to the canonical
homeomorphism of its fibres. -/
def StratifiedProductChart.fibreHomeomorph {t : S} (ht : t ∈ V) : fiberSpace f s ≃ₜ fiberSpace f t where
  toFun x := ⟨(C.homeomorph (⟨t,ht⟩,x)).val,C.projection _⟩
  invFun z := (C.homeomorph.symm (embedFibre ht z)).2
  left_inv x := by
    change (C.homeomorph.symm (C.homeomorph (⟨t,ht⟩,x))).2 = x
    rw [Homeomorph.symm_apply_apply]
  right_inv z := by
    let y := C.homeomorph.symm (embedFibre ht z)
    have h₀ : y.1.val = t := by
      have h := C.projection y
      change f (C.homeomorph (C.homeomorph.symm (embedFibre ht z))).val = y.1.val at h
      rw [Homeomorph.apply_symm_apply] at h
      exact h.symm.trans z.property
    have hy : (⟨t,ht⟩,y.2) = y := Prod.ext (Subtype.ext h₀.symm) rfl
    apply Subtype.ext
    change (C.homeomorph (⟨t,ht⟩,y.2)).val = z.val
    rw [hy]
    exact congrArg Subtype.val (C.homeomorph.apply_symm_apply (embedFibre ht z))
  continuous_toFun := (continuous_subtype_val.comp <| C.homeomorph.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_snd.comp (C.homeomorph.symm.continuous.comp (continuous_embedFibre ht))

theorem StratifiedProductChart.fibreHomeomorph_regular {t : S} (ht : t ∈ V) (x : fiberSpace f s) :
    (C.fibreHomeomorph ht x).val ∈ R ↔ x.val ∈ R := C.regular (⟨t,ht⟩,x)

private def regularLine (q : CubicBranchParameter) (S : Set ℂ) : Set (cubicWitnessLineTotal q S) :=
  {z | z.val.2 ∉ range (movingSectionAmbientPoint (branchLineFromWitness q z.val.1.val).rows
    (branchLineFromWitness q z.val.1.val).gamma)}

private theorem regularLine_fibre_iff (q : CubicBranchParameter) {S : Set ℂ} (s : S) (z : cubicWitnessLineFiber q s) :
    z.val ∈ regularLine q S ↔
      cubicWitnessLineFiberHomeomorph q s z ∈ cubicFamilyOpen (branchLineFromWitness q s.val).toPlaneParameter := by
  let Q (t : S) := z.val.val.2 ∉ range (movingSectionAmbientPoint (branchLineFromWitness q t.val).rows
    (branchLineFromWitness q t.val).gamma)
  exact Iff.of_eq (congrArg Q z.property)

/-- The literal local product charts supplied by a stratified
trivialization give local fibre comparisons of the pairs used by Deligne
intersection cohomology. -/
theorem cubicLineRegularPairwiseTrivial_of_stratifiedProducts (q : CubicBranchParameter) (S : Set ℂ)
    (h : ∀ s : S, ∃ V : Opens (TopCat.of S), s ∈ V ∧
      Nonempty (StratifiedProductChart (cubicWitnessLineProjectionMap q S) (regularLine q S) s V)) :
    CubicLineRegularPairwiseTrivial q S := by
  intro s
  obtain ⟨V,hV,⟨C⟩⟩ := h s
  filter_upwards [V.2.mem_nhds hV] with t ht
  refine ⟨C.fibreHomeomorph ht,fun x => ?_⟩
  exact ((regularLine_fibre_iff q s x).symm.trans (C.fibreHomeomorph_regular ht x).symm).trans
    (regularLine_fibre_iff q t (C.fibreHomeomorph ht x))

#print axioms StratifiedProductChart.fibreHomeomorph_regular
#print axioms cubicLineRegularPairwiseTrivial_of_stratifiedProducts

end
end MumfordUpstream.StratifiedProductFiber
