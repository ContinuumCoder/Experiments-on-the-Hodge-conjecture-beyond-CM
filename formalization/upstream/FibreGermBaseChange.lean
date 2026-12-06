import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.LocalSystemLiftedGerms

/-! The Betti class of a total space defines a continuous family of germs
on the base of a Cartesian family. The proof compares sections on actual
open inverse images and uses the actual stalk-to-fibre restrictions. -/

namespace Mumford.FiberBettiStalk

open CategoryTheory Opposite Set Filter TopologicalSpace
open TopCat.Presheaf
open Mumford.CurveFiberStalk (fiberInclusion)
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev P := @fiberBettiPresheaf

variable {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T}
  {a : Y ⟶ X} {b : T ⟶ S} (w : a ≫ f = g ≫ b)

include w in
private theorem square_apply (y : Y) : f (a y) = b (g y) :=
  ConcreteCategory.congr_hom w y

/-- The map of the actual topological fibres of a commutative square. -/
def fibreBaseChangeMap (t : T) : fiberSpace g t ⟶ fiberSpace f (b t) :=
  TopCat.ofHom ⟨fun y => ⟨a y.val, (square_apply w y.val).trans (congrArg b y.property)⟩,
    (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private abbrev inverseBaseOpen (U : Opens S) := (Opens.map b).obj U

private def preimageOpenMap (U : Opens S) :
    TopCat.of ((Opens.map g).obj (inverseBaseOpen (b := b) U)) ⟶ TopCat.of ((Opens.map f).obj U) := by
  let D := (Opens.map g).obj (inverseBaseOpen (b := b) U)
  let h (y : D) : a y.val ∈ (Opens.map f).obj U := by
    change f (a y.val) ∈ U
    exact (square_apply w y.val).symm ▸ y.property
  exact TopCat.ofHom ⟨fun y => ⟨a y.val,h y⟩,
    (a.hom.continuous.comp continuous_subtype_val).subtype_mk h⟩

private theorem germ_fibreBaseChange (n : ℕ) (U : Opens S) (t : T) (h : b t ∈ U)
    (c : (P f n).obj (op U)) :
    let V := inverseBaseOpen (b := b) U
    stalkToFiberBetti g t n ((P g n).germ V t h (PB (preimageOpenMap w U) n c)) =
      PB (fibreBaseChangeMap w t) n (stalkToFiberBetti f (b t) n ((P f n).germ U (b t) h c)) := by
  dsimp only
  simp only [← ConcreteCategory.comp_apply, germ_stalkToFiberBetti]
  have he : fiberToOpen g t (inverseBaseOpen (b := b) U) h ≫ preimageOpenMap w U =
      fibreBaseChangeMap w t ≫ fiberToOpen f (b t) U h := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  have hPull := congrArg (fun k => PB k n) he
  simp only [PB, Functor.singularCohomologyPullback_comp] at hPull
  exact ConcreteCategory.congr_hom hPull c

private theorem germ_fibreTotal (n : ℕ) (V : Opens T) (t : T) (ht : t ∈ V)
    (z : Basic.singularCohomology Q Y n) :
    stalkToFiberBetti g t n ((P g n).germ V t ht (PB ((Opens.map g).obj V).inclusion' n z)) =
      PB (fiberInclusion g t) n z := by
  simp only [← ConcreteCategory.comp_apply, germ_stalkToFiberBetti]
  have he : fiberToOpen g t V ht ≫ ((Opens.map g).obj V).inclusion' = fiberInclusion g t := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  have hPull := congrArg (fun k => PB k n) he
  simp only [PB, Functor.singularCohomologyPullback_comp] at hPull
  exact ConcreteCategory.congr_hom hPull z

theorem continuous_fibreGerms_of_totalClass (n : ℕ) (z : Basic.singularCohomology Q Y n)
    (hSource : ∀ t, Function.Injective (stalkToFiberBetti g t n))
    (hTarget : ∀ t, Function.Injective
      (fun u => PB (fibreBaseChangeMap w t) n (stalkToFiberBetti f (b t) n u)))
    (v : ∀ t, (P f n).stalk (b t))
    (hv : ∀ t, PB (fibreBaseChangeMap w t) n (stalkToFiberBetti f (b t) n (v t)) =
      PB (fiberInclusion g t) n z) :
    Continuous (fun t : T => (⟨b t,v t⟩ : EtaleSpace (P f n))) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto (fun x : T => (⟨b x,v x⟩ : EtaleSpace (P f n))) (𝓝 t) (𝓝 ⟨b t,v t⟩)
  conv => arg 3; rw [nhds_generateFrom]
  simp only [tendsto_iInf, mem_ofPred_eq, tendsto_principal]
  rintro _ ⟨ht, U, c, rfl⟩
  obtain ⟨htU, htC⟩ := ht
  change v t = (P f n).germ U (b t) htU c at htC
  let V := inverseBaseOpen (b := b) U
  let cV : (P g n).obj (op V) := PB (preimageOpenMap w U) n c
  let zV : (P g n).obj (op V) := PB ((Opens.map g).obj V).inclusion' n z
  have htV : t ∈ V := htU
  have hEqual : (P g n).germ V t htV cV = (P g n).germ V t htV zV := by
    apply hSource t
    rw [germ_fibreBaseChange w n U t htU c, germ_fibreTotal n V t htV z, ← htC, hv]
  obtain ⟨W, htW, i, j, hW⟩ := (P g n).germ_eq t htV htV cV zV hEqual
  filter_upwards [W.isOpen.mem_nhds htW] with x hx
  have hxU : b x ∈ U := i.le hx
  refine ⟨hxU, hTarget x ?_⟩
  have hG : (P g n).germ V x hxU cV = (P g n).germ V x hxU zV := by
    rw [← (P g n).germ_res_apply i x hx cV, ← (P g n).germ_res_apply j x hx zV, hW]
  dsimp only
  rw [hv x, ← germ_fibreBaseChange w n U x hxU c, ← germ_fibreTotal n V x hxU z, hG]

#print axioms continuous_fibreGerms_of_totalClass

end

end Mumford.FiberBettiStalk
