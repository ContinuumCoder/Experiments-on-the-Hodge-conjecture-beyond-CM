import Mathlib.Topology.Sheaves.Sheafify
import Mumford.CurveDerivedLocalEdge
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.LerayFiberRestriction

/-!
# A section of the Betti direct image is detected by one fiber

Connected product charts identify the fiber restrictions along base
paths. An actual section of the associated sheaf is locally represented
by a Betti class of an open inverse image, so its zero-germ locus is both
open and closed. This gives the ordinary germ-injectivity input to the
geometric Leray comparison.
-/

namespace Mumford.FiberSectionGerm

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk Mumford.CurveDerivedLocalEdge
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.LerayFiberRestriction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

private def productInclusion {T F : TopCat.{0}} (t : T) : F ⟶ TopCat.of (T × F) :=
  TopCat.ofHom (ContinuousMap.prodMk (.const F t) (.id F))

/-- A path-connected product chart with its actual identifications on
each fiber. The homeomorphism is required to give the indicated fiber
inclusion at every base point of the chart. -/
structure ConnectedProductChart {X S : TopCat.{0}} (f : X ⟶ S) (U : Opens S) where
  model : TopCat.{0}
  homeomorphism : TopCat.of (U × model) ≅ TopCat.of ((Opens.map f).obj U)
  fiber : ∀ u : U, model ≅ fiberSpace f u.val
  overFiber : ∀ u : U, (fiber u).hom ≫ fiberToOpen f u.val U u.property =
    productInclusion (T := TopCat.of U) (F := model) u ≫ homeomorphism.hom
  paths : ∀ u v : U, Nonempty (Path u v)

private def productInclusionHomotopy {X S : TopCat.{0}} {f : X ⟶ S} {U : Opens S}
    (C : ConnectedProductChart f U) {u v : U} (γ : Path u v) :
    TopCat.Homotopy (productInclusion (T := TopCat.of U) (F := C.model) u ≫ C.homeomorphism.hom)
      (productInclusion (T := TopCat.of U) (F := C.model) v ≫ C.homeomorphism.hom) where
  toContinuousMap := C.homeomorphism.hom.hom.comp (ContinuousMap.prodMap γ.toContinuousMap (.id C.model))
  map_zero_left x := by change C.homeomorphism.hom (γ 0, x) = C.homeomorphism.hom (u, x); rw [γ.source]
  map_one_left x := by change C.homeomorphism.hom (γ 1, x) = C.homeomorphism.hom (v, x); rw [γ.target]

private theorem restriction_zero_iff {X S : TopCat.{0}} {f : X ⟶ S} {U : Opens S}
    (C : ConnectedProductChart f U) (n : ℕ) (x : (fiberBettiPresheaf f n).obj (op U)) (u v : U) :
    Functor.singularCohomologyPullback Q (fiberToOpen f u.val U u.property) n x = 0 ↔
      Functor.singularCohomologyPullback Q (fiberToOpen f v.val U v.property) n x = 0 := by
  obtain ⟨γ⟩ := C.paths u v
  let a := Functor.singularCohomologyPullback Q (fiberToOpen f u.val U u.property) n
  let b := Functor.singularCohomologyPullback Q (fiberToOpen f v.val U v.property) n
  let g := Functor.singularCohomologyPullback Q (C.fiber u).hom n
  let h := Functor.singularCohomologyPullback Q (C.fiber v).hom n
  have hg : IsIso g := ((Functor.singularCohomologyFunctor Q n).mapIso (C.fiber u).op).isIso_hom
  have hh : IsIso h := ((Functor.singularCohomologyFunctor Q n).mapIso (C.fiber v).op).isIso_hom
  have w := Homotopy.singularCohomologyPullback_eq Q (productInclusionHomotopy C γ) n
  rw [← C.overFiber u, ← C.overFiber v, Functor.singularCohomologyPullback_comp,
    Functor.singularCohomologyPullback_comp] at w
  have he : g (a x) = h (b x) := ConcreteCategory.congr_hom w x
  change a x = 0 ↔ b x = 0
  constructor
  · intro z
    apply (ConcreteCategory.bijective_of_isIso h).1
    simp only [← he, z, map_zero]
  · intro z
    apply (ConcreteCategory.bijective_of_isIso g).1
    simp only [he, z, map_zero]

private abbrev bettiSheaf {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) : RationalSheaves S :=
  (presheafToSheaf (Opens.grothendieckTopology S) Coeff).obj (fiberBettiPresheaf f n)

/-- The germ of an actual section of the sheafified Betti restriction
presheaf determines that section on a connected base with product charts. -/
theorem bettiSheaf_germ_injective {X S : TopCat.{0}} [PreconnectedSpace S] (f : X ⟶ S) (n : ℕ) (s : S)
    (hbasis : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S) (ht : t ∈ U), U ≤ V ∧ Nonempty (ProductChart f t U ht))
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧ Nonempty (ConnectedProductChart f U)) :
    Function.Injective (evalGerm s (bettiSheaf f n)).hom := by
  apply (injective_iff_map_eq_zero _).2
  intro σ hσ
  let P := fiberBettiPresheaf f n
  let F := bettiSheaf f n
  let u : P ⟶ F.1 := CategoryTheory.toSheafify (Opens.grothendieckTopology S) P
  let zeroLocus : Set S := {t | evalGerm t F σ = 0}
  have hloc (t : S) : ∃ (U : Opens S), t ∈ U ∧ ∀ y ∈ U, y ∈ zeroLocus ↔ t ∈ zeroLocus := by
    have hsu : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology S) P) := inferInstance
    obtain ⟨V, hv, ⟨c, hc⟩, ht⟩ := (TopCat.Presheaf.isLocallySurjective_iff u).mp hsu ⊤ σ t (by trivial)
    obtain ⟨U, htU, hUV, ⟨C⟩⟩ := hchart t V ht
    let r : U ⟶ V := homOfLE hUV
    let d := P.map r.op c
    have hu : u.app (op U) d = F.1.map (homOfLE (show U ≤ ⊤ from le_top)).op σ := by
      have w : u.app (op U) d = F.1.map r.op (u.app (op V) c) :=
        ConcreteCategory.congr_hom (u.naturality r.op) c
      change u.app (op V) c = F.1.map (homOfLE hv).op σ at hc
      rw [hc] at w
      exact w.trans ((ConcreteCategory.congr_hom (F.1.map_comp _ _) σ).symm)
    have hg (y : U) : y.val ∈ zeroLocus ↔
        Functor.singularCohomologyPullback Q (fiberToOpen f y.val U y.property) n d = 0 := by
      let T := TopCat.Presheaf.stalkFunctor Coeff y.val
      have hTo : IsIso (T.map u) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y.val Coeff P
      have hF : IsIso (stalkToFiberBetti f y.val n) := stalkToFiberBetti_isIso f y.val n (hbasis y.val)
      have gunit : T.map u (P.germ U y.val y.property d) = evalGerm y.val F σ := by
        rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hu]
        exact TopCat.Presheaf.germ_res_apply F.1 (homOfLE (show U ≤ ⊤ from le_top)) y.val y.property σ
      have gfiber : stalkToFiberBetti f y.val n (P.germ U y.val y.property d) =
          Functor.singularCohomologyPullback Q (fiberToOpen f y.val U y.property) n d :=
        ConcreteCategory.congr_hom (germ_stalkToFiberBetti f y.val n U y.property) d
      change evalGerm y.val F σ = 0 ↔ _
      calc
        _ ↔ T.map u (P.germ U y.val y.property d) = 0 := Iff.of_eq (congrArg (· = 0) gunit.symm)
        _ ↔ P.germ U y.val y.property d = 0 := map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (T.map u)).1
        _ ↔ stalkToFiberBetti f y.val n (P.germ U y.val y.property d) = 0 :=
          (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (stalkToFiberBetti f y.val n)).1).symm
        _ ↔ _ := Iff.of_eq (congrArg (· = 0) gfiber)
    refine ⟨U, htU, fun y hy => ?_⟩
    exact (hg ⟨y, hy⟩).trans ((restriction_zero_iff C n d ⟨y, hy⟩ ⟨t, htU⟩).trans (hg ⟨t, htU⟩).symm)
  have ho : IsOpen zeroLocus := isOpen_iff_forall_mem_open.mpr fun t ht => by
    obtain ⟨U, hU, h⟩ := hloc t
    exact ⟨U, fun y hy => (h y hy).2 ht, U.isOpen, hU⟩
  have hc : IsClosed zeroLocus := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun t ht => by
    obtain ⟨U, hU, h⟩ := hloc t
    exact ⟨U, fun y hy hz => ht ((h y hy).1 hz), U.isOpen, hU⟩)
  have hfull : zeroLocus = Set.univ := (show IsClopen zeroLocus from ⟨hc, ho⟩).eq_univ ⟨s, hσ⟩
  apply TopCat.Presheaf.section_ext F ⊤ σ 0
  intro t ht
  have z : t ∈ zeroLocus := hfull ▸ Set.mem_univ t
  exact z.trans (map_zero _).symm

private abbrev upperImage {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncGE (n : ℤ)).obj (directImageConstant f)

private abbrev upperSheaf {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (upperImage f n)

/-- Truncation in degrees below (n) leaves the (n)-th derived direct
image sheaf unchanged. -/
def upperSheafIso {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f) ≅ upperSheaf f n := by
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
  let T := (t.triangleLTGE (n : ℤ)).obj (directImageConstant f)
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)
  have hT := t.triangleLTGE_distinguished (n : ℤ) (directImageConstant f)
  let U := (shortComplexOfDistTriangle T hT).map H
  let V := (shortComplexOfDistTriangle T.rotate (rot_of_distTriang _ hT)).map H
  have h₀ : T.obj₁.IsLE ((n : ℤ) - 1) := by
    change ((t.truncLT (n : ℤ)).obj (directImageConstant f)).IsLE ((n : ℤ) - 1)
    infer_instance
  have h₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE ((n : ℤ) - 2) := t.isLE_shift T.obj₁ ((n : ℤ) - 1) 1 ((n : ℤ) - 2) (by omega)
  have z₀ : IsZero (H.obj T.obj₁) := DerivedCategory.Plus.isZero_homology_of_isLE _ ((n : ℤ) - 1) n (by omega)
  have z₁ : IsZero (H.obj (T.obj₁⟦(1 : ℤ)⟧)) := DerivedCategory.Plus.isZero_homology_of_isLE _ ((n : ℤ) - 2) n (by omega)
  have hm : Mono U.g := (U.exact_iff_mono (z₀.eq_of_src _ _)).mp (H.map_distinguished_exact T hT)
  have he : Epi V.f := (V.exact_iff_epi (z₁.eq_of_tgt _ _)).mp (H.map_distinguished_exact T.rotate (rot_of_distTriang _ hT))
  have hi : IsIso (H.map T.mor₂) := (isIso_iff_mono_and_epi _).mpr ⟨hm, he⟩
  exact asIso (H.map T.mor₂)

/-- Global sections of the genuine higher direct-image sheaf are
determined by one germ under the supplied connected product charts. -/
theorem upperSheaf_germ_injective {X S : TopCat.{0}} [PreconnectedSpace S] (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S)
    (hbasis : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S) (ht : t ∈ U), U ≤ V ∧ Nonempty (ProductChart f t U ht))
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧ Nonempty (ConnectedProductChart f U)) :
    Function.Injective (evalGerm s (upperSheaf f n)).hom := by
  let e := (TopCat.Sheaf.forget Coeff S).mapIso ((upperSheafIso f n).symm ≪≫ directImageBettiSheafIso f I n)
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⊤))).1
  apply bettiSheaf_germ_injective f n s hbasis hchart
  have w := TopCat.Presheaf.stalkFunctor_map_germ ⊤ s (by trivial) e.hom
  exact (ConcreteCategory.congr_hom w x).symm.trans
    ((congrArg ((TopCat.Presheaf.stalkFunctor Coeff s).map e.hom).hom h).trans (ConcreteCategory.congr_hom w y))

/-- The article's degree-five rational Leray identification with the
actual geometric restriction kernel, given the product charts and two
affine-cohomological vanishing statements. -/
theorem degreeOneToBetti_range_eq_fiberKernel_of_connectedProductCharts {X S : TopCat.{0}} [PreconnectedSpace S]
    (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (s : S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f)))
    (hbasis : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S) (ht : t ∈ U), U ≤ V ∧ Nonempty (ProductChart f t U ht))
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V →
      ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧ Nonempty (ConnectedProductChart f U)) :
    LinearMap.range (degreeOneToBetti f I s h₅ h₆) =
      (Functor.singularCohomologyPullback Q (fiberInclusion f s) 5).hom.ker :=
  degreeOneToBetti_range_eq_fiberKernel f I s h₅ h₆ (hbasis s) (upperSheaf_germ_injective f I 5 s hbasis hchart)

#print axioms bettiSheaf_germ_injective
#print axioms degreeOneToBetti_range_eq_fiberKernel_of_connectedProductCharts

end

end Mumford.FiberSectionGerm
