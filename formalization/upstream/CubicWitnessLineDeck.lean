import MumfordUpstream.CubicWitnessLineWhitneyData
import MumfordUpstream.FiberBettiStalk

/-! The global involution of the certified line acts on the actual
total family and specializes to the intrinsic fibre involutions. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Topology
open Mumford.CubicPlaneConfiguration Mumford.FiberBettiStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev lineBase (S : Set ℂ) := TopCat.of S
private abbrev lineTotal (q : CubicBranchParameter) (S : Set ℂ) := TopCat.of (cubicWitnessLineTotal q S)

def cubicWitnessLineProjectionMap (q : CubicBranchParameter) (S : Set ℂ) : lineTotal q S ⟶ lineBase S :=
  TopCat.ofHom ⟨cubicWitnessLineProjection q S,continuous_fst.comp continuous_subtype_val⟩

def cubicWitnessLineDeck (q : CubicBranchParameter) (S : Set ℂ) :
    cubicWitnessLineTotal q S ≃ₜ cubicWitnessLineTotal q S :=
  ((Homeomorph.refl S).prodCongr ambientSignHomeomorphism).subtype fun z =>
    (ambientSign_mem_cubicAnalyticLocus_iff _ z.2).symm

theorem cubicWitnessLineDeck_over (q : CubicBranchParameter) (S : Set ℂ) :
    (TopCat.isoOfHomeo (cubicWitnessLineDeck q S)).hom ≫ cubicWitnessLineProjectionMap q S =
      cubicWitnessLineProjectionMap q S := rfl

abbrev cubicWitnessLineFiber (q : CubicBranchParameter) {S : Set ℂ} (s : S) :=
  fiberSpace (cubicWitnessLineProjectionMap q S) s

/-- The topological fibre is identified with the actual compact
coefficient specialization through its original ambient point. -/
def cubicWitnessLineFiberHomeomorph (q : CubicBranchParameter) {S : Set ℂ} (s : S) :
    cubicWitnessLineFiber q s ≃ₜ CubicFamilyFibre (branchLineFromWitness q s.val).toPlaneParameter where
  toFun z := ⟨z.val.val.2, by
    have hz : z.val.val.1 = s := z.property
    change z.val.val.2 ∈ cubicAnalyticLocus (coefficients (branchLineFromWitness q s.val).rows
      (branchLineFromWitness q s.val).gamma)
    let member (t : S) := z.val.val.2 ∈ cubicAnalyticLocus
      (coefficients (branchLineFromWitness q t.val).rows (branchLineFromWitness q t.val).gamma)
    exact Eq.mp (congrArg member hz) (show member z.val.val.1 from z.val.property)⟩
  invFun z := ⟨⟨(s,z.val),z.property⟩,rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun := (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

def cubicWitnessLineFiberDeck (q : CubicBranchParameter) {S : Set ℂ} (s : S) :
    cubicWitnessLineFiber q s ≃ₜ cubicWitnessLineFiber q s :=
  (cubicWitnessLineDeck q S).subtype (fun _ => Iff.rfl)

theorem cubicWitnessLineFiberHomeomorph_deck (q : CubicBranchParameter) {S : Set ℂ} (s : S)
    (z : cubicWitnessLineFiber q s) :
    cubicWitnessLineFiberHomeomorph q s (cubicWitnessLineFiberDeck q s z) =
      cubicFamilyFibreInvolution (branchLineFromWitness q s.val).toPlaneParameter (cubicWitnessLineFiberHomeomorph q s z) :=
  Subtype.ext rfl

#print axioms cubicWitnessLineFiberHomeomorph
#print axioms cubicWitnessLineFiberHomeomorph_deck

end
end MumfordUpstream.CubicAmbientTopology
