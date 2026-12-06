import MumfordUpstream.StratifiedProductFiber
import Mathlib.Topology.Homotopy.Contractible

/-! A stratified product gives the Betti product chart at every
point of its base, both on the full space and on the marked open. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory Set TopologicalSpace
open Mumford.FiberBettiStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {s : S} {V : Opens S}

def StratifiedProductChart.rebase (C : StratifiedProductChart f R s V) {t : S} (ht : t ∈ V) :
    StratifiedProductChart f R t V where
  homeomorph := ((Homeomorph.refl V).prodCongr (C.fibreHomeomorph ht).symm).trans C.homeomorph
  projection y := C.projection (y.1,(C.fibreHomeomorph ht).symm y.2)
  regular y := (C.regular (y.1,(C.fibreHomeomorph ht).symm y.2)).trans (by
    have h := C.fibreHomeomorph_regular ht ((C.fibreHomeomorph ht).symm y.2)
    simpa only [Homeomorph.apply_symm_apply] using h.symm)

def StratifiedProductChart.bettiChart (C : StratifiedProductChart f R s V) {t : S}
    (ht : t ∈ V) (H : ContinuousMap.Homotopy (.const V ⟨t,ht⟩) (.id V)) :
    ProductChart f t V ht where
  homeomorphism := TopCat.isoOfHomeo (C.rebase ht).homeomorph
  contraction := H
  overFiber := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (C.homeomorph (⟨t,ht⟩,(C.fibreHomeomorph ht).symm x)).val = x.val
    exact congrArg (fun z : fiberSpace f t => z.val) ((C.fibreHomeomorph ht).apply_symm_apply x)

theorem StratifiedProductChart.nonempty_bettiChart (C : StratifiedProductChart f R s V)
    [ContractibleSpace V] {t : S} (ht : t ∈ V) : Nonempty (ProductChart f t V ht) := by
  obtain ⟨c,⟨H⟩⟩ := id_nullhomotopic V
  let q := PathConnectedSpace.somePath (⟨t,ht⟩ : V) c
  let Q : ContinuousMap.Homotopy (.const V ⟨t,ht⟩) (.const V c) :=
    ⟨⟨fun z => q z.1,q.continuous.comp continuous_fst⟩,fun _ => q.source,fun _ => q.target⟩
  exact ⟨C.bettiChart ht (Q.trans H.symm)⟩

/-- The marked subspace with the restriction of the actual projection. -/
def markedProjection (f : X ⟶ S) (R : Set X) : TopCat.of R ⟶ S :=
  TopCat.ofHom ⟨fun z => f z.val,f.hom.continuous.comp continuous_subtype_val⟩

/-- Restrict a stratified chart to the marked subspace, recording the
same base and the actual marked fibre. -/
def StratifiedProductChart.restrictMarked (C : StratifiedProductChart f R s V) :
    StratifiedProductChart (markedProjection f R) univ s V := by
  let fR := markedProjection f R
  let v (p : V × fiberSpace fR s) : V × fiberSpace f s :=
    (p.1,⟨p.2.val.val,p.2.property⟩)
  let w (z : ↥(fR ⁻¹' (V : Set S))) : ↥(f ⁻¹' (V : Set S)) :=
    ⟨z.val.val,z.property⟩
  let F (p : V × fiberSpace fR s) : ↥(fR ⁻¹' (V : Set S)) :=
    ⟨⟨(C.homeomorph (v p)).val,(C.regular (v p)).mpr p.2.val.property⟩,(C.homeomorph (v p)).property⟩
  let G (z : ↥(fR ⁻¹' (V : Set S))) : V × fiberSpace fR s :=
    let p := C.homeomorph.symm (w z)
    let hp : p.2.val ∈ R := (C.regular p).mp (by
      rw [Homeomorph.apply_symm_apply]; exact z.val.property)
    (p.1,⟨⟨p.2.val,hp⟩,p.2.property⟩)
  have hF (p : V × fiberSpace fR s) : w (F p) = C.homeomorph (v p) := rfl
  have hG (z : ↥(fR ⁻¹' (V : Set S))) : v (G z) = C.homeomorph.symm (w z) := rfl
  refine ⟨⟨⟨F,G,?_,?_⟩,?_,?_⟩,fun p => C.projection (v p),fun _ => iff_of_true (mem_univ _) (mem_univ _)⟩
  · intro p
    have hEq : v (G (F p)) = v p := by rw [hG,hF,Homeomorph.symm_apply_apply]
    have h₁ := congrArg (fun q : V × fiberSpace f s => q.1) hEq
    have h₂ := congrArg (fun q : V × fiberSpace f s => q.2.val) hEq
    exact Prod.ext h₁ (Subtype.ext (Subtype.ext h₂))
  · intro z
    have hEq : w (F (G z)) = w z := by rw [hF,hG,Homeomorph.apply_symm_apply]
    have hVal := congrArg (fun q : ↥(f ⁻¹' (V : Set S)) => q.val) hEq
    exact Subtype.ext (Subtype.ext hVal)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (C.homeomorph.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
  · have hw : Continuous w := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := C.homeomorph.symm.continuous.comp hw
    exact (continuous_fst.comp hc).prodMk (((continuous_subtype_val.comp
      (continuous_snd.comp hc)).subtype_mk _).subtype_mk _)

#print axioms StratifiedProductChart.nonempty_bettiChart
#print axioms StratifiedProductChart.restrictMarked

end
end MumfordUpstream.StratifiedProductFiber
