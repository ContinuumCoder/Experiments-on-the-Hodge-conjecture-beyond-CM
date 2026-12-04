import OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Betti cohomology of a fiber as a stalk

The comparison uses the actual fiber and the presheaf of actual singular
cohomology groups of inverse images of opens. A cofinal system of product
charts with contracting base neighborhoods gives an isomorphism. The
comparison carries an actual germ to its restriction to the fiber.
-/

namespace Mumford.FiberBettiStalk

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat.Presheaf Opposite
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The fiber with its subspace topology. -/
abbrev fiberSpace {X S : TopCat.{0}} (f : X ⟶ S) (s : S) : TopCat := TopCat.of {x : X // f x = s}

/-- The actual inclusion of the fiber into the inverse image of an open. -/
def fiberToOpen {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (U : Opens S) (hs : s ∈ U) :
    fiberSpace f s ⟶ TopCat.of ((Opens.map f).obj U) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, by change f x.val ∈ U; rw [x.property]; exact hs⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Rational Betti groups of the actual open inverse images. -/
abbrev fiberBettiPresheaf {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) : S.Presheaf (ModuleCat.{0} ℚ) :=
  TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) f |>.obj (singularCohomologyPresheaf Q X n)

private theorem fiberToOpen_comp {X S : TopCat.{0}} (f : X ⟶ S) (s : S)
    {U V : Opens S} (r : U ⟶ V) (hs : s ∈ U) :
    fiberToOpen f s U hs ≫ (Opens.toTopCat X).map ((Opens.map f).map r) = fiberToOpen f s V (r.le hs) := by
  ext x
  rfl

private def fiberBettiCocone {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℕ) :
    Cocone ((OpenNhds.inclusion s).op ⋙ fiberBettiPresheaf f n) where
  pt := Basic.singularCohomology Q (fiberSpace f s) n
  ι.app U := Functor.singularCohomologyPullback Q (fiberToOpen f s U.unop.1 U.unop.2) n
  ι.naturality {U V} r := by
    change Functor.singularCohomologyPullback Q ((Opens.toTopCat X).map ((Opens.map f).map r.unop)) n ≫
        Functor.singularCohomologyPullback Q (fiberToOpen f s V.unop.1 V.unop.2) n =
      Functor.singularCohomologyPullback Q (fiberToOpen f s U.unop.1 U.unop.2) n ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.singularCohomologyPullback_comp, fiberToOpen_comp]

/-- Restriction of a germ of cohomology classes to an actual fiber. -/
def stalkToFiberBetti {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℕ) :
    (fiberBettiPresheaf f n).stalk s ⟶ Basic.singularCohomology Q (fiberSpace f s) n :=
  colimit.desc _ (fiberBettiCocone f s n)

/-- The comparison on an actual germ is the actual fiber pullback. -/
theorem germ_stalkToFiberBetti {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℕ) (U : Opens S) (hs : s ∈ U) :
    (fiberBettiPresheaf f n).germ U s hs ≫ stalkToFiberBetti f s n =
      Functor.singularCohomologyPullback Q (fiberToOpen f s U hs) n :=
  colimit.ι_desc (fiberBettiCocone f s n) (op ⟨U, hs⟩)

private def productFiber {T F : TopCat.{0}} (t : T) : F ⟶ TopCat.of (T × F) :=
  TopCat.ofHom (ContinuousMap.prodMk (.const F t) (.id F))

private def productProjection (T F : TopCat.{0}) : TopCat.of (T × F) ⟶ F :=
  TopCat.ofHom ContinuousMap.snd

private def productHomotopy {T F : TopCat.{0}} (t : T)
    (h : ContinuousMap.Homotopy (.const T t) (.id T)) :
    TopCat.Homotopy (productProjection T F ≫ productFiber t) (𝟙 (TopCat.of (T × F))) where
  toContinuousMap := (h.toContinuousMap.comp (.prodMk ContinuousMap.fst (ContinuousMap.fst.comp ContinuousMap.snd))).prodMk
    (ContinuousMap.snd.comp ContinuousMap.snd)
  map_zero_left x := Prod.ext (h.map_zero_left x.1) rfl
  map_one_left x := Prod.ext (h.map_one_left x.1) rfl

private def productFiberBettiIso {T F : TopCat.{0}} (t : T)
    (h : ContinuousMap.Homotopy (.const T t) (.id T)) (n : ℕ) :
    Basic.singularCohomology Q (TopCat.of (T × F)) n ≅ Basic.singularCohomology Q F n where
  hom := Functor.singularCohomologyPullback Q (productFiber t) n
  inv := Functor.singularCohomologyPullback Q (productProjection T F) n
  hom_inv_id := by
    rw [← Functor.singularCohomologyPullback_comp, Homotopy.singularCohomologyPullback_eq Q (productHomotopy t h) n,
      Functor.singularCohomologyPullback_id]
  inv_hom_id := by
    rw [← Functor.singularCohomologyPullback_comp, show productFiber t ≫ productProjection T F = 𝟙 F by rfl,
      Functor.singularCohomologyPullback_id]

/-- A local product chart with a chosen contraction of the base toward
the point. Compatibility witnesses that its fiber map is the actual inclusion. -/
structure ProductChart {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (U : Opens S) (hs : s ∈ U) where
  homeomorphism : TopCat.of (U × fiberSpace f s) ≅ TopCat.of ((Opens.map f).obj U)
  contraction : ContinuousMap.Homotopy (.const U ⟨s, hs⟩) (.id U)
  overFiber : productFiber (T := TopCat.of U) ⟨s, hs⟩ ≫ homeomorphism.hom = fiberToOpen f s U hs

/-- Restriction from a contractible product chart to its actual fiber is a
Betti isomorphism. -/
theorem fiberToOpen_isIso {X S : TopCat.{0}} {f : X ⟶ S} {s : S} {U : Opens S} {hs : s ∈ U}
    (C : ProductChart f s U hs) (n : ℕ) : IsIso (Functor.singularCohomologyPullback Q (fiberToOpen f s U hs) n) := by
  rw [← C.overFiber, Functor.singularCohomologyPullback_comp]
  have : IsIso (Functor.singularCohomologyPullback Q C.homeomorphism.hom n) :=
    ((Functor.singularCohomologyFunctor Q n).mapIso C.homeomorphism.op).isIso_hom
  have : IsIso (Functor.singularCohomologyPullback Q
      (productFiber (T := TopCat.of U) (F := fiberSpace f s) ⟨s, hs⟩) n) :=
    (productFiberBettiIso (T := TopCat.of U) (F := fiberSpace f s) ⟨s, hs⟩ C.contraction n).isIso_hom
  infer_instance

/-- The map from the Betti stalk to the fiber is an isomorphism in the
presence of a basis of the supplied contractible local product charts. -/
theorem stalkToFiberBetti_isIso {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℕ)
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U), U ≤ V ∧ Nonempty (ProductChart f s U hs)) :
    IsIso (stalkToFiberBetti f s n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · apply (injective_iff_map_eq_zero (stalkToFiberBetti f s n).hom).2
    intro a ha
    obtain ⟨V, hV, c, rfl⟩ := (fiberBettiPresheaf f n).exists_germ_eq a
    obtain ⟨U, hU, hUV, ⟨C⟩⟩ := hbasis V hV
    have hI : IsIso (Functor.singularCohomologyPullback Q (fiberToOpen f s U hU) n) := fiberToOpen_isIso C n
    let r : U ⟶ V := homOfLE hUV
    let d := (fiberBettiPresheaf f n).map r.op c
    have hd : (fiberBettiPresheaf f n).germ U s hU d = (fiberBettiPresheaf f n).germ V s hV c :=
      (fiberBettiPresheaf f n).germ_res_apply r s hU c
    have hzero : Functor.singularCohomologyPullback Q (fiberToOpen f s U hU) n d = 0 := by
      calc
        _ = stalkToFiberBetti f s n ((fiberBettiPresheaf f n).germ U s hU d) :=
          (ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s n U hU) d).symm
        _ = stalkToFiberBetti f s n ((fiberBettiPresheaf f n).germ V s hV c) :=
          congrArg (stalkToFiberBetti f s n).hom hd
        _ = 0 := ha
    have hdz : d = 0 := by
      apply (ConcreteCategory.bijective_of_isIso
        (Functor.singularCohomologyPullback Q (fiberToOpen f s U hU) n)).1
      rw [map_zero]
      exact hzero
    rw [← hd, hdz, map_zero]
  · intro a
    obtain ⟨U, hU, _, ⟨C⟩⟩ := hbasis ⊤ (by trivial)
    have hI : IsIso (Functor.singularCohomologyPullback Q (fiberToOpen f s U hU) n) := fiberToOpen_isIso C n
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso
      (Functor.singularCohomologyPullback Q (fiberToOpen f s U hU) n)).2 a
    refine ⟨(fiberBettiPresheaf f n).germ U s hU c, ?_⟩
    rw [← ConcreteCategory.comp_apply, germ_stalkToFiberBetti]
    exact hc

#print axioms germ_stalkToFiberBetti
#print axioms stalkToFiberBetti_isIso

end

end Mumford.FiberBettiStalk
