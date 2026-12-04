import Mumford.SimplyConnectedLocalSheaf
import MumfordUpstream.CurveFiberStalk

/-!
# Contractible product charts for the rational higher direct images

The genuine higher direct image is the sheafification of the Betti
restriction presheaf. On a connected product chart, a representative
of any one germ extends over the chart and determines the whole section.
-/

namespace Mumford.FiberLocalSystem

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk Mumford.SimplyConnectedLocalSheaf
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {S : TopCat.{0}} (P : S.Presheaf Coeff)

private abbrev F := (presheafToSheaf (Opens.grothendieckTopology S) Coeff).obj P
private abbrev Fp : S.Presheaf Coeff := (F P).1
private abbrev η : P ⟶ Fp P := CategoryTheory.toSheafify (Opens.grothendieckTopology S) P

private theorem associated_germ_injective (U : Opens S) [PreconnectedSpace U]
    (hP : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (W : Opens S), t ∈ W ∧ W ≤ V ∧
      ∀ y (hW : y ∈ W), Function.Bijective (P.germ W y hW).hom)
    (x : S) (hx : x ∈ U) : Function.Injective ((Fp P).germ U x hx).hom := by
  apply (injective_iff_map_eq_zero _).2
  intro σ hσ
  let Z : Set U := {t | (Fp P).germ U t.val t.property σ = 0}
  have hloc (t : U) : ∃ (V : Set U), IsOpen V ∧ t ∈ V ∧ ∀ y ∈ V, y ∈ Z ↔ t ∈ Z := by
    have hsu : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S)
        (η P) := inferInstance
    obtain ⟨V, hVU, ⟨c, hc⟩, htV⟩ := (TopCat.Presheaf.isLocallySurjective_iff (η P)).mp hsu U σ t.val t.property
    obtain ⟨W, htW, hWV, hW⟩ := hP t.val V htV
    let r : W ⟶ V := homOfLE hWV
    let a : V ⟶ U := homOfLE hVU
    let d := P.map r.op c
    have hd : (η P).app (op W) d = (Fp P).map (r ≫ a).op σ := by
      have w : (η P).app (op W) d = (Fp P).map r.op ((η P).app (op V) c) :=
        ConcreteCategory.congr_hom ((η P).naturality r.op) c
      change (η P).app (op V) c = (Fp P).map a.op σ at hc
      rw [hc] at w
      exact w.trans ((ConcreteCategory.congr_hom ((Fp P).map_comp _ _) σ).symm)
    have hg (y : U) (hy : y.val ∈ W) : y ∈ Z ↔ d = 0 := by
      let T := TopCat.Presheaf.stalkFunctor Coeff y.val
      have hT : IsIso (T.map (η P)) :=
        TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y.val Coeff P
      have he : T.map (η P) (P.germ W y.val hy d) = (Fp P).germ U y.val y.property σ := by
        rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hd]
        exact TopCat.Presheaf.germ_res_apply (Fp P) (r ≫ a) y.val hy σ
      change (Fp P).germ U y.val y.property σ = 0 ↔ d = 0
      rw [← he, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (T.map (η P))).1]
      exact map_eq_zero_iff _ (hW y.val hy).injective
    exact ⟨Subtype.val ⁻¹' W, W.isOpen.preimage continuous_subtype_val, htW,
      fun y hy => (hg y hy).trans (hg t htW).symm⟩
  have ho : IsOpen Z := isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨V, hVo, hV, he⟩ := hloc y
    exact ⟨V, fun z hz => (he z hz).2 hy, hVo, hV⟩
  have hc : IsClosed Z := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨V, hVo, hV, he⟩ := hloc y
    exact ⟨V, fun z hz hZ => hy ((he z hz).1 hZ), hVo, hV⟩)
  have hfull : Z = Set.univ := (show IsClopen Z from ⟨hc, ho⟩).eq_univ ⟨⟨x, hx⟩, hσ⟩
  apply TopCat.Presheaf.section_ext (F P) U σ 0
  intro y hy
  have z : (⟨y, hy⟩ : U) ∈ Z := hfull ▸ Set.mem_univ _
  exact z.trans (map_zero _).symm

private theorem associated_hasLocalGermBasis
    (hP : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧
      IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Function.Bijective (P.germ U y hy).hom) :
    HasLocalGermBasis (F P) := by
  intro x V hxV
  obtain ⟨U, hx, hUV, hConn, hU⟩ := hP x V hxV
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn
  refine ⟨U, hx, hUV, fun y hy => ⟨associated_germ_injective P U ?_ y hy, ?_⟩⟩
  · intro t V ht
    obtain ⟨W, hWt, hWV, _, hW⟩ := hP t V ht
    exact ⟨W, hWt, hWV, hW⟩
  · intro a
    let T := TopCat.Presheaf.stalkFunctor Coeff y
    have hT : IsIso (T.map (η P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y Coeff P
    obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (T.map (η P))).2 a
    obtain ⟨c, hc⟩ := (hU y hy).surjective b
    refine ⟨(η P).app (op U) c, ?_⟩
    have he := TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy (η P) c
    rw [hc, hb] at he
    exact he.symm

/-- On a basis of connected open sets on which the same product
trivialization supplies contraction data at every point, the actual
higher direct-image sheaf is locally constant. -/
theorem directImage_hasLocalGermBasis {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (I : InjectiveResolution (constantRationalSheaf X))
    (n : ℕ)
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧
      IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    HasLocalGermBasis ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj
      (directImageConstant f)) := by
  let P := fiberBettiPresheaf f n
  have hb (y : S) (V : Opens S) (hy : y ∈ V) :
      ∃ (U : Opens S) (hU : y ∈ U), U ≤ V ∧ Nonempty (ProductChart f y U hU) := by
    obtain ⟨U, hU, hUV, _, hC⟩ := hchart y V hy
    exact ⟨U, hU, hUV, hC y hU⟩
  have hP : HasLocalGermBasis (F P) := associated_hasLocalGermBasis P (fun x V hx => by
    obtain ⟨U, hU, hUV, hc, hC⟩ := hchart x V hx
    refine ⟨U, hU, hUV, hc, fun y hy => ?_⟩
    let g := stalkToFiberBetti f y n
    have hg : IsIso g := stalkToFiberBetti_isIso f y n (hb y)
    have hcomp : IsIso (P.germ U y hy ≫ g) := by
      rw [show P.germ U y hy ≫ g = _ from germ_stalkToFiberBetti f y n U hy]
      exact fiberToOpen_isIso (hC y hy).some n
    have hz : Function.Bijective (fun z => g (P.germ U y hy z)) :=
      ConcreteCategory.bijective_of_isIso (P.germ U y hy ≫ g)
    refine ⟨fun u v e => hz.injective (congrArg g e), fun a => ?_⟩
    obtain ⟨z, hz⟩ := hz.surjective (g a)
    exact ⟨z, (ConcreteCategory.bijective_of_isIso g).injective hz⟩)
  let e := (TopCat.Sheaf.forget Coeff S).mapIso (directImageBettiSheafIso f I n)
  let R : S.Presheaf Coeff := ((DerivedCategory.Plus.homologyFunctor
    (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)).1
  intro x V hxV
  obtain ⟨U, hx, hUV, hU⟩ := hP x V hxV
  refine ⟨U, hx, hUV, fun y hy => ?_⟩
  let T := TopCat.Presheaf.stalkFunctor Coeff y
  let Au := e.app (op U)
  let B := T.mapIso e
  change Function.Bijective (R.germ U y hy).hom
  have he (z : R.obj (op U)) : B.hom (R.germ U y hy z) = (Fp P).germ U y hy (Au.hom z) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U y hy e.hom) z
  refine ⟨fun u v huv => (ConcreteCategory.bijective_of_isIso Au.hom).injective ((hU y hy).injective
    ((he u).symm.trans ((congrArg B.hom huv).trans (he v)))), fun a => ?_⟩
  obtain ⟨b, hb⟩ := (hU y hy).surjective (B.hom a)
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso Au.hom).surjective b
  exact ⟨c, (ConcreteCategory.bijective_of_isIso B.hom).injective
    ((he c).trans ((congrArg ((Fp P).germ U y hy).hom hc).trans hb))⟩

/-- Local constant germs for the genuine higher direct-image sheaf. -/
theorem directImage_hasLocalGermCharts {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (I : InjectiveResolution (constantRationalSheaf X))
    (n : ℕ)
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧
      IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    HasLocalGermCharts ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj
      (directImageConstant f)) :=
  HasLocalGermBasis.hasLocalGermCharts _ (directImage_hasLocalGermBasis f I n hchart)

#print axioms directImage_hasLocalGermBasis
#print axioms directImage_hasLocalGermCharts

end

end Mumford.FiberLocalSystem
