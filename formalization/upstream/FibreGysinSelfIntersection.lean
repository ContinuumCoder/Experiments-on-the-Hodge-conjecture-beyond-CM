import MumfordUpstream.SupportedPushforward
import MumfordUpstream.FiberBettiStalk

/-! The Gysin image of a fibre restricts to zero on the same fibre.
A local product moves its inclusion off its support. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Coniveau Mumford.FiberBettiStalk
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped unitInterval

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q

/-- A map homotopic to an inclusion but disjoint from its image
annihilates classes Gysin-pushed along the inclusion. -/
theorem pullback_pushforward_eq_zero_of_disjoint_homotopy {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (k : TopCat.of F.analyticSpace ⟶ TopCat.of X.analyticSpace)
    (H : TopCat.Homotopy (pointsMap j) k) (hDisjoint : Disjoint (range k) (range (pointsMap j)))
    (p q n : ℕ) (hF : p + n = 2 * F.complexDimension) (hX : q + n = 2 * X.complexDimension)
    (a : F.rationalCohomology p) : pullback j q (pushforward j p q n hF hX a) = 0 := by
  let Z := range (pointsMap j)
  have hZ : IsClosed Z := (isCompact_range (pointsMap j).hom.continuous).isClosed
  let x := pushforward j p q n hF hX a
  have hx : x ∈ supportedCohomology X Z q :=
    pushforward_mem_supportedCohomology_in_degree j p q n hF hX hZ (fun z => ⟨z, rfl⟩) a
  rw [supportedCohomology_eq_ker, LinearMap.mem_ker] at hx
  have hx0 : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) Zᶜ q x = 0 := hx
  let k' : TopCat.of F.analyticSpace ⟶ TopCat.of (Zᶜ : Set X.analyticSpace) := TopCat.ofHom
    ⟨fun u => ⟨k u, fun hu => (Set.disjoint_left.mp hDisjoint) ⟨u, rfl⟩ hu⟩,
      k.hom.continuous.subtype_mk _⟩
  have hk : k = k' ≫ subspaceInclusion (TopCat.of X.analyticSpace) Zᶜ := by
    ext z
    rfl
  calc
    pullback j q x = PB k q x :=
      ConcreteCategory.congr_hom (Homotopy.singularCohomologyPullback_eq Q H q) x
    _ = PB k' q ((subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) Zᶜ q) x) := by
      have h := ConcreteCategory.congr_hom
        (Functor.singularCohomologyPullback_comp Q k'
          (subspaceInclusion (TopCat.of X.analyticSpace) Zᶜ) q) x
      rw [hk]
      exact h
    _ = 0 := by rw [hx0, map_zero]

private def productSlice {A D : TopCat.{0}} (t : A) : D ⟶ TopCat.of (A × D) :=
  TopCat.ofHom (ContinuousMap.prodMk (.const D t) (.id D))

/-- The actual local product yields a second disjoint slice. Its base
point need only differ from the marked point of the original slice. -/
theorem pullback_pushforward_eq_zero_of_productChart {X F : Variety} {Y S : TopCat.{0}}
    (j : F.toOver ⟶ X.toOver) (g : Y ⟶ TopCat.of X.analyticSpace) (hg : Function.Injective g)
    (f : Y ⟶ S) (s : S) (U : Opens S) (hs : s ∈ U) (C : ProductChart f s U hs)
    (e : TopCat.of F.analyticSpace ≅ fiberSpace f s) (t : U) (ht : t ≠ ⟨s, hs⟩)
    (hj : pointsMap j = e.hom ≫ fiberToOpen f s U hs ≫ ((Opens.map f).obj U).inclusion' ≫ g)
    (p q n : ℕ) (hF : p + n = 2 * F.complexDimension) (hX : q + n = 2 * X.complexDimension)
    (a : F.rationalCohomology p) :
    pullback j q (pushforward j p q n hF hX a) = 0 := by
  let z : U := ⟨s, hs⟩
  let u : TopCat.of (U × fiberSpace f s) ⟶ TopCat.of X.analyticSpace :=
    C.homeomorphism.hom ≫ ((Opens.map f).obj U).inclusion' ≫ g
  have hu : Function.Injective u := hg.comp
    (Subtype.val_injective.comp (ConcreteCategory.bijective_of_isIso C.homeomorphism.hom).injective)
  have hj' : pointsMap j = e.hom ≫ productSlice (A := TopCat.of U) z ≫ u := by
    have hc : productSlice (A := TopCat.of U) z ≫ C.homeomorphism.hom = fiberToOpen f s U hs :=
      C.overFiber
    rw [hj, ← hc]
    simp [u, Category.assoc]
  let k := e.hom ≫ productSlice (A := TopCat.of U) t ≫ u
  have hDis : Disjoint (range k) (range (pointsMap j)) := by
    rw [hj']
    apply Set.disjoint_left.mpr
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    apply ht
    change u (z, e.hom w) = u (t, e.hom v) at hw
    exact (congrArg Prod.fst (hu hw)).symm
  let path : C(I, U) := C.contraction.toContinuousMap.comp
    (ContinuousMap.prodMk (.id I) (.const I t))
  have hp₀ : path 0 = z := C.contraction.map_zero_left t
  have hp₁ : path 1 = t := C.contraction.map_one_left t
  have H : TopCat.Homotopy (pointsMap j) k := by
    rw [hj']
    exact
      { toContinuousMap := u.hom.comp
          ((path.comp ContinuousMap.fst).prodMk (e.hom.hom.comp ContinuousMap.snd))
        map_zero_left v := by change u (path 0, e.hom v) = u (z, e.hom v); rw [hp₀]
        map_one_left v := by change u (path 1, e.hom v) = u (t, e.hom v); rw [hp₁] }
  exact pullback_pushforward_eq_zero_of_disjoint_homotopy j k H hDis p q n hF hX a

#print axioms pullback_pushforward_eq_zero_of_disjoint_homotopy
#print axioms pullback_pushforward_eq_zero_of_productChart

end
end Mumford.Betti
