import MumfordUpstream.FamilyBettiPullbackFibre
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! A global class gives the sectionwise cup map on actual Betti
coefficient presheaves. Its stalk is cup product on the fibre. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory Limits Opposite TopCat.Presheaf TopologicalSpace
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev M := ModuleCat.{0} ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev Op {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

private def cupMap (X : TopCat.{0}) {n : ℕ} (a : H X n) : H X 0 ⟶ H X (n + 0) :=
  ModuleCat.ofHom (singularCohomologyCup X n 0 a)

private theorem cupMap_naturality {X Y : TopCat.{0}} (j : Y ⟶ X) {n : ℕ} (a : H X n) :
    cupMap X a ≫ PB j (n + 0) = PB j 0 ≫ cupMap Y (PB j n a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => singularCohomologyCup_pullback j n 0 a x

variable {X S : TopCat.{0}} (f : X ⟶ S) {n : ℕ} (a : H X n)

private abbrev U {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) := (Opens.map f).obj V

private theorem cupMap_restriction {V W : Opens S} (j : V ⟶ W) :
    let i := (Opens.toTopCat X).map ((Opens.map f).map j)
    cupMap (Op (U f W)) (PB (U f W).inclusion' n a) ≫ PB i (n + 0) =
      PB i 0 ≫ cupMap (Op (U f V)) (PB (U f V).inclusion' n a) := by
  intro i
  have h : i ≫ (U f W).inclusion' = (U f V).inclusion' := by ext x; rfl
  have hj := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q i (U f W).inclusion' n) a
  change PB (i ≫ (U f W).inclusion') n a = PB i n (PB (U f W).inclusion' n a) at hj
  rw [h] at hj
  exact (cupMap_naturality i _).trans (congrArg (fun z => PB i 0 ≫ cupMap (Op (U f V)) z) hj.symm)

/-- Multiplication by a class defined on the total space, using its
literal restriction on every inverse image of an open set. -/
def globalClassCupBettiPresheaf : fiberBettiPresheaf f 0 ⟶ fiberBettiPresheaf f (n + 0) where
  app V := cupMap (Op (U f V.unop)) (PB (U f V.unop).inclusion' n a)
  naturality _ _ j := (cupMap_restriction f a j.unop).symm

/-- Multiplication by the literal restriction to an actual fibre. -/
def globalClassCupOnFibre (s : S) : H (fiberSpace f s) 0 ⟶ H (fiberSpace f s) (n + 0) :=
  cupMap (fiberSpace f s) (PB (fiberInclusion f s) n a)

theorem globalClassCupBettiPresheaf_stalk (s : S) :
    (stalkFunctor M s).map (globalClassCupBettiPresheaf f a) ≫ stalkToFiberBetti f s (n + 0) =
      stalkToFiberBetti f s 0 ≫ globalClassCupOnFibre f a s := by
  let η := globalClassCupBettiPresheaf f a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨V,hV,c,rfl⟩ := (fiberBettiPresheaf f 0).exists_germ_eq x
  simp only [ConcreteCategory.comp_apply]
  change stalkToFiberBetti f s (n + 0) (((stalkFunctor M s).map η)
    ((fiberBettiPresheaf f 0).germ V s hV c)) = _
  rw [stalkFunctor_map_germ_apply V s hV η c]
  let j := fiberToOpen f s V hV
  have h : j ≫ (U f V).inclusion' = fiberInclusion f s := by ext y; rfl
  have hj := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q j (U f V).inclusion' n) a
  change PB (j ≫ (U f V).inclusion') n a = PB j n (PB (U f V).inclusion' n a) at hj
  rw [h] at hj
  have hCup := ConcreteCategory.congr_hom (cupMap_naturality j (PB (U f V).inclusion' n a)) c
  change PB j (n + 0) (η.app (op V) c) = cupMap (fiberSpace f s)
    (PB j n (PB (U f V).inclusion' n a)) (PB j 0 c) at hCup
  rw [← hj] at hCup
  exact (ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s (n + 0) V hV) (η.app (op V) c)).trans
    (hCup.trans (congrArg (globalClassCupOnFibre f a s).hom
      (ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s 0 V hV) c).symm))

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) M := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget M) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- The global cup map defines an isomorphism of the Betti coefficient
sheaves as soon as its geometric-fibre maps are isomorphisms. -/
theorem globalClassCupBettiSheaf_isIso
    (hBasis : ∀ (s : S) (V : Opens S), s ∈ V → ∃ (W : Opens S) (hs : s ∈ W),
      W ≤ V ∧ Nonempty (ProductChart f s W hs))
    (hFibre : ∀ s, IsIso (globalClassCupOnFibre f a s)) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology S) M).map (globalClassCupBettiPresheaf f a)) := by
  let p := globalClassCupBettiPresheaf f a
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro s
  let T := stalkFunctor M s
  let c := stalkToFiberBetti f s 0
  let d := stalkToFiberBetti f s (n + 0)
  let u := globalClassCupOnFibre f a s
  let _ : IsIso c := stalkToFiberBetti_isIso f s 0 (hBasis s)
  let _ : IsIso d := stalkToFiberBetti_isIso f s (n + 0) (hBasis s)
  let _ : IsIso u := hFibre s
  have hComp : T.map p ≫ d = c ≫ u := globalClassCupBettiPresheaf_stalk f a s
  let _ : IsIso (T.map p ≫ d) := hComp.symm ▸ inferInstanceAs (IsIso (c ≫ u))
  let _ : IsIso (T.map p) := IsIso.of_isIso_comp_right (T.map p) d
  let e₀ := T.map (toSheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf f 0))
  let e₁ := T.map (toSheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf f (n + 0)))
  let _ : IsIso e₀ := stalkFunctor_map_unit_toSheafify_isIso (X := S) s M _
  let _ : IsIso e₁ := stalkFunctor_map_unit_toSheafify_isIso (X := S) s M _
  let q := T.map (sheafifyMap (Opens.grothendieckTopology S) p)
  have hNat : T.map p ≫ e₁ = e₀ ≫ q := by
    change T.map p ≫ T.map _ = T.map _ ≫ T.map _
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (toSheafify_naturality (Opens.grothendieckTopology S) p)
  let _ : IsIso (e₀ ≫ q) := hNat ▸ inferInstanceAs (IsIso (T.map p ≫ e₁))
  change IsIso q
  exact IsIso.of_isIso_comp_left e₀ q

#print axioms globalClassCupBettiPresheaf_stalk
#print axioms globalClassCupBettiSheaf_isIso

end

end MumfordUpstream.FamilyBettiPullback

