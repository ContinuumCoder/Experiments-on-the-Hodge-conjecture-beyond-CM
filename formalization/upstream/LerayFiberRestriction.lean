import Mathlib.Topology.Sheaves.Stalks
import Mumford.CurveDerivedGlobalGerm
import Mumford.CurveDerivedLocalEdge
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.CompactPunctureGerms

/-!
# Fiber restriction of the native first Leray step

The same injective model computes total-space cohomology, the global
sections of the derived direct image, and the geometric fiber germ.
The first truncation step vanishes under actual Betti restriction to the
fiber by the naturality of that germ.
-/

namespace Mumford.LerayFiberRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.CurveDerivedGlobalGerm Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open Mumford.CurveDerivedLocalEdge
open MumfordUpstream.CompactPunctureGerms
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where
  map_add := by
    intro A B g h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private abbrev sourceModel {X : TopCat.{0}} (I : InjectiveResolution (constantRationalSheaf X)) :=
  (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj (ofInjectiveResolution X I).terms

private abbrev targetModel {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X)) :=
  (rationalSheafPushforward f).mapCochainComplexPlus.obj (sourceModel I)

private def targetModelIso {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X)) :
    DerivedCategory.Plus.Q.obj (targetModel f I) ≅ directImageConstant f :=
  asIso ((rationalSheafPushforward f).rightDerivedFunctorPlusUnit.app (sourceModel I)) ≪≫
    (derivedRationalPushforward f).mapIso (ofInjectiveResolution X I).resolve

private def targetInjectiveModel {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X)) :
    CochainComplex.Plus (InjectiveObject (RationalSheaves S)) := by
  let K := targetModel f I
  let d := Classical.choose K.property
  have hd : K.obj.IsStrictlyGE d := Classical.choose_spec K.property
  have hI (j : ℤ) : Injective (K.obj.X j) := by
    let := rationalPushforward_preservesInjectives f
    change Injective ((rationalSheafPushforward f).obj ((InjectiveObject.ι (RationalSheaves X)).obj
      ((ofInjectiveResolution X I).terms.obj.X j)))
    infer_instance
  let L : CochainComplex (InjectiveObject (RationalSheaves S)) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj hI
  have hL : L.IsStrictlyGE d := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hd
  exact ⟨L, ⟨d, hL⟩⟩

private def imageGermDiagram {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X))
    (s : S) (n : ℤ) : InjectiveGermDiagram s (targetModel f I) (directImageConstant f) n :=
  injectiveGermDiagram s (targetInjectiveModel f I) (directImageConstant f) (targetModelIso f I) n

private abbrev lowerDirectImage {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :=
  ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLT n).obj (directImageConstant f)

private abbrev lowerInclusion {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    lowerDirectImage f n ⟶ directImageConstant f :=
  ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLTι n).app (directImageConstant f)

private def normalizedTotalBettiIso {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S) :
    (rationalHypercohomology S (n : ℤ)).obj (directImageConstant f) ≅ Basic.singularCohomology Q X n :=
  (imageGermDiagram f I s (n : ℤ)).sections ≪≫
    (totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)).symm ≪≫ (totalBettiSheafIso f I n).symm

private def diagramStalkToFiber {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S) :=
  (imageGermDiagram f I s (n : ℤ)).stalk.hom ≫
    (directImageStalkModelIso f (ofInjectiveResolution X I) (n : ℤ) s).inv ≫ derivedStalkToFiberBetti f I n s

private theorem normalizedTotalBetti_comp_fiberRestriction {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S) :
    (normalizedTotalBettiIso f I n s).hom ≫ Functor.singularCohomologyPullback Q (fiberInclusion f s) n =
      (DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)).map ((derivedGlobalGerm s).app (directImageConstant f)) ≫
        diagramStalkToFiber f I n s := by
  let D := imageGermDiagram f I s (n : ℤ)
  let T := totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)
  let G := totalBettiSheafIso f I n
  let β := (directImageStalkModelIso f (ofInjectiveResolution X I) (n : ℤ) s).inv ≫ derivedStalkToFiberBetti f I n s
  rw [← totalCohomologyToDerivedStalk_fiber f I n s]
  change (D.sections.hom ≫ T.inv ≫ G.inv) ≫ G.hom ≫
    (T.hom ≫ TopCat.Presheaf.germ (directImageModelPresheaf f (ofInjectiveResolution X I) (n : ℤ)) ⊤ s
      (by trivial) ≫ β) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc D.sections.hom, ← D.commute]
  exact Category.assoc _ _ _

/-- The native first Leray step mapped into actual Betti cohomology,
using the same fixed model as in the fiber comparison. -/
def firstStepToBetti {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X))
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (n : ℕ) (s : S) :
    (rationalHypercohomology S (n : ℤ)).obj (lowerDirectImage f (n : ℤ)) ⟶ Basic.singularCohomology Q X n :=
  (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ)) ≫ (normalizedTotalBettiIso f I n s).hom

theorem firstStepToBetti_injective {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X))
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (n : ℕ) (s : S) : Function.Injective (firstStepToBetti f I n s).hom := by
  let a := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
  let e := hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)
  have ha : Function.Injective a.hom := by
    intro u v h
    apply lerayStepOne_injective f (n : ℤ)
    exact congrArg e.hom.hom h
  exact (ConcreteCategory.bijective_of_isIso (normalizedTotalBettiIso f I n s).hom).1.comp ha

/-- The image of the real first Leray step is killed by ordinary
Betti restriction to the actual topological fiber. -/
theorem firstStepToBetti_comp_fiberRestriction_zero {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S) :
    firstStepToBetti f I n s ≫ Functor.singularCohomologyPullback Q (fiberInclusion f s) n = 0 := by
  let H := DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)
  let g := (derivedGlobalGerm s).app (directImageConstant f)
  let α := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
  unfold firstStepToBetti
  rw [Category.assoc, normalizedTotalBetti_comp_fiberRestriction]
  calc
    _ = (α ≫ H.map g) ≫ diagramStalkToFiber f I n s := (Category.assoc α (H.map g) _).symm
    _ = 0 := by rw [lowerTruncation_germ_zero s (directImageConstant f) (n : ℤ), zero_comp]

/-- The first Leray class vanishes on the entire inverse image of a
neighborhood of the given base point. This holds also at singular fibres,
since the zero germ is taken in the original Betti presheaf. -/
theorem firstStepToBetti_exists_neighborhood_restrict_zero {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S)
    (u : (rationalHypercohomology S (n : ℤ)).obj (lowerDirectImage f (n : ℤ))) :
    ∃ U : Opens S, s ∈ U ∧ Functor.singularCohomologyPullback Q ((Opens.map f).obj U).inclusion' n
      (firstStepToBetti f I n s u) = 0 := by
  let P := fiberBettiPresheaf f n
  let B : P.obj (op ⊤) ≅ Basic.singularCohomology Q X n :=
    OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularCohomologyPresheafTopIso Q X n
  let e := directImageModelBettiPresheafIso f I n
  let D := imageGermDiagram f I s (n : ℤ)
  let α := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
  let T := totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)
  have hz : firstStepToBetti f I n s ≫ B.inv ≫ P.germ ⊤ s (by trivial) = 0 := by
    change (α ≫ D.sections.hom ≫ (T.inv ≫ T.hom ≫ e.inv.app (op ⊤) ≫ B.hom)) ≫
      B.inv ≫ P.germ ⊤ s (by trivial) = 0
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← TopCat.Presheaf.stalkFunctor_map_germ, ← Category.assoc D.sections.hom,
      ← D.commute]
    simp only [← Category.assoc]
    have hzero : α ≫ (DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)).map
        ((derivedGlobalGerm s).app (directImageConstant f)) = 0 :=
      lowerTruncation_germ_zero s (directImageConstant f) (n : ℤ)
    rw [hzero, zero_comp, zero_comp]
  let c := B.inv (firstStepToBetti f I n s u)
  have hc : P.germ ⊤ s (by trivial) c = P.germ ⊤ s (by trivial) 0 := by
    have h := ConcreteCategory.congr_hom hz u
    change P.germ ⊤ s (by trivial) c = 0 at h
    exact h.trans ((P.germ ⊤ s (by trivial)).hom.map_zero).symm
  obtain ⟨U, hs, r, q, h⟩ := P.germ_eq s (by trivial) (by trivial) c 0 hc
  let j := (Opens.toTopCat X).map ((Opens.map f).map r)
  have hj : j ≫ (Opens.inclusionTopIso X).hom = ((Opens.map f).obj U).inclusion' := by
    ext x
    rfl
  rw [map_zero] at h
  change Functor.singularCohomologyPullback Q j n
    (Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n (firstStepToBetti f I n s u)) = 0 at h
  have he := Functor.singularCohomologyPullback_comp Q j (Opens.inclusionTopIso X).hom n
  rw [hj] at he
  exact ⟨U, hs, (ConcreteCategory.congr_hom he (firstStepToBetti f I n s u)).trans h⟩

/-- The chosen point indexes the proof of the comparison. The global
first-step map itself is independent of that point. -/
theorem firstStepToBetti_independent_of_point {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s t : S) :
    firstStepToBetti f I n s = firstStepToBetti f I n t := by
  rfl

/-- The native compact Leray edge, on actual rational singular cohomology. -/
def bettiCompactLerayEdge {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S) :=
  (normalizedTotalBettiIso f I n s).inv ≫
    (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom ≫ lerayEdge f (n : ℤ)

/-- A compact Betti class with zero native Leray edge has a zero
restriction on a neighborhood of every fibre. -/
theorem bettiCompactLerayEdge_zero_neighborhood {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s t : S)
    (x : Basic.singularCohomology Q X n) (hx : bettiCompactLerayEdge f I n s x = 0) :
    ∃ U : Opens S, t ∈ U ∧ Functor.singularCohomologyPullback Q ((Opens.map f).obj U).inclusion' n x = 0 := by
  let E := normalizedTotalBettiIso f I n s
  let F := hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)
  let A := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
  have h := (show F.hom (E.inv x) ∈ (lerayEdge f (n : ℤ)).hom.ker from hx)
  rw [← lerayStepOne_range_eq_ker_edge] at h
  obtain ⟨u, hu⟩ := h
  have hU : A u = E.inv x := (ConcreteCategory.bijective_of_isIso F.hom).injective hu
  have hxU : firstStepToBetti f I n s u = x := by
    change E.hom (A u) = x
    rw [hU]
    exact ConcreteCategory.congr_hom E.inv_hom_id x
  rw [firstStepToBetti_independent_of_point f I n s t] at hxU
  rw [← hxU]
  exact firstStepToBetti_exists_neighborhood_restrict_zero f I n t u

private def degreeOneToLower {X S : TopCat.{0}} (f : X ⟶ S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    rationalSheafCohomology S 1 (directImageSheafFour f) ≃ₗ[ℚ]
      (rationalHypercohomology S 5).obj (lowerDirectImage f 5) :=
  (lerayDegreeOneEquivKernel f h₅ h₆).trans (lerayStepOneEquivKernel f 5).symm

/-- In degree five, the actual degree-one local-system cohomology group
maps directly to ordinary Betti cohomology under the lower-tail vanishing. -/
def degreeOneToBetti {X S : TopCat.{0}} (f : X ⟶ S) (I : InjectiveResolution (constantRationalSheaf X))
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (s : S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    rationalSheafCohomology S 1 (directImageSheafFour f) →ₗ[ℚ] Basic.singularCohomology Q X 5 :=
  (firstStepToBetti f I 5 s).hom.comp (degreeOneToLower f h₅ h₆).toLinearMap

/-- The degree-one term injects into the kernel of actual Betti fiber
restriction. Both maps are constructed from the same injective model. -/
theorem degreeOneToBetti_injective_and_restricts_zero {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (s : S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    Function.Injective (degreeOneToBetti f I s h₅ h₆) ∧
      LinearMap.range (degreeOneToBetti f I s h₅ h₆) ≤ (Functor.singularCohomologyPullback Q (fiberInclusion f s) 5).hom.ker := by
  refine ⟨(firstStepToBetti_injective f I 5 s).comp (degreeOneToLower f h₅ h₆).injective, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  exact ConcreteCategory.congr_hom (firstStepToBetti_comp_fiberRestriction_zero f I 5 s)
    (degreeOneToLower f h₅ h₆ x)

private abbrev upperDirectImage {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :=
  ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncGE n).obj (directImageConstant f)

/-- The geometric first-step image is the joint kernel of the actual
Betti neighborhood germs, without a local-system hypothesis. -/
theorem firstStepToBetti_range_iff_all_germs_zero {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s₀ : S)
    (x : Basic.singularCohomology Q X n) :
    x ∈ (firstStepToBetti f I n s₀).hom.range ↔ ∀ s : S, bettiNeighborhoodGerm f n s x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩ s
    apply (bettiNeighborhoodGerm_eq_zero_iff f n s _).mpr
    rw [firstStepToBetti_independent_of_point f I n s₀ s]
    exact firstStepToBetti_exists_neighborhood_restrict_zero f I n s v
  · intro hx
    let E := normalizedTotalBettiIso f I n s₀
    let v := E.inv x
    have hv : E.hom v = x := ConcreteCategory.congr_hom E.inv_hom_id x
    let H := DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)
    let K := directImageConstant f
    have hg (s : S) : H.map ((derivedGlobalGerm s).app K) v = 0 := by
      let B := singularCohomologyPresheafTopIso Q X n
      let P := fiberBettiPresheaf f n
      let e := directImageModelBettiPresheafIso f I n
      let D := imageGermDiagram f I s (n : ℤ)
      let T := totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)
      let g := P.germ ⊤ s (by trivial)
      let t := (TopCat.Presheaf.stalkFunctor Coeff s).map e.inv
      have hz : E.hom ≫ bettiNeighborhoodGerm f n s =
          H.map ((derivedGlobalGerm s).app K) ≫ D.stalk.hom ≫ t := by
        change (D.sections.hom ≫ (T.inv ≫ T.hom ≫ e.inv.app (op ⊤) ≫ B.hom)) ≫ B.inv ≫ g = _
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
        rw [← TopCat.Presheaf.stalkFunctor_map_germ, ← Category.assoc D.sections.hom, ← D.commute]
        exact Category.assoc _ _ _
      let C := D.stalk.hom ≫ t
      have hC : Function.Injective C.hom := (ConcreteCategory.bijective_of_isIso C).1
      apply hC
      have h := ConcreteCategory.congr_hom hz v
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hv, hx s] at h
      exact h.symm.trans (map_zero _).symm
    let U := upperDirectImage f (n : ℤ)
    let q : K ⟶ U := ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncGEπ (n : ℤ)).app K
    let π := (rationalHypercohomology S (n : ℤ)).map q
    let : U.IsGE (n : ℤ) := by unfold U; infer_instance
    have hπ : π v = 0 := by
      apply upperDegreeGerms_eq_zero s₀ U (n : ℤ)
      intro s
      have h := congrArg (fun a => H.map a) ((derivedGlobalGerm s).naturality q)
      rw [Functor.map_comp, Functor.map_comp] at h
      exact (ConcreteCategory.congr_hom h v).trans
        ((congrArg (H.map ((sheafStalk s).rightDerivedFunctorPlus.map q)).hom (hg s)).trans (map_zero _))
    let F := hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)
    have hF : (lerayEdge f (n : ℤ)).hom (F.hom v) = 0 := by
      have he := ConcreteCategory.congr_hom F.hom_inv_id v
      exact (congrArg π.hom he).trans hπ
    obtain ⟨u,hu⟩ := (show F.hom v ∈ (lerayStepOne f (n : ℤ)).hom.range from
      (lerayStepOne_range_eq_ker_edge f (n : ℤ)).symm ▸ LinearMap.mem_ker.mpr hF)
    let a := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
    have ha : a u = v := (ConcreteCategory.bijective_of_isIso F.hom).1 hu
    exact ⟨u,(congrArg E.hom.hom ha).trans hv⟩

/-- A positive-degree neighborhood germ on the open immersion itself
vanishes by the native direct-image stalk comparison. -/
theorem bettiNeighborhoodGerm_of_open_image {X S : TopCat.{0}} (f : X ⟶ S)
    (hj : Topology.IsOpenEmbedding f) (I : InjectiveResolution (constantRationalSheaf X))
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (n : ℕ) (hn : 0 < n) (u : X) (x : Basic.singularCohomology Q X n) :
    bettiNeighborhoodGerm f n (f u) x = 0 := by
  have h := positiveDirectImageStalk_isZero f hj.isInducing u (n : ℤ) (by exact_mod_cast hn)
  have hz := h.of_iso (directImageBettiStalkIso f I n (f u)).symm
  let k := bettiNeighborhoodGerm f n (f u)
  have hk : k = 0 := hz.eq_of_tgt k 0
  exact (ConcreteCategory.congr_hom hk x).trans rfl

/-- A single actual fiber detects the first Leray quotient when the
higher direct-image sheaf in that degree has injective global-section
evaluation at that point. This is the ordinary connected local-system
condition, stated here as an explicit checkable hypothesis. -/
theorem firstStepToBetti_range_eq_fiberKernel {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : S)
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U), U ≤ V ∧ Nonempty (ProductChart f s U hs))
    (heval : Function.Injective (evalGerm s ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj
      (upperDirectImage f (n : ℤ)))).hom) :
    LinearMap.range (firstStepToBetti f I n s).hom = (Functor.singularCohomologyPullback Q (fiberInclusion f s) n).hom.ker := by
  apply le_antisymm
  · rintro x ⟨u, rfl⟩
    exact LinearMap.mem_ker.mpr (ConcreteCategory.congr_hom (firstStepToBetti_comp_fiberRestriction_zero f I n s) u)
  · intro x hx
    let E := normalizedTotalBettiIso f I n s
    let v := E.inv x
    have hv : E.hom v = x := ConcreteCategory.congr_hom E.inv_hom_id x
    let β := diagramStalkToFiber f I n s
    have hβ : IsIso β := by
      have := derivedStalkToFiberBetti_isIso f I n s hbasis
      unfold β diagramStalkToFiber
      infer_instance
    let H := DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)
    let K := directImageConstant f
    let U := upperDirectImage f (n : ℤ)
    let g := H.map ((derivedGlobalGerm s).app K)
    have hg : g v = 0 := by
      apply (ConcreteCategory.bijective_of_isIso β).1
      have e := ConcreteCategory.congr_hom (normalizedTotalBetti_comp_fiberRestriction f I n s) v
      rw [map_zero]
      exact e.symm.trans (congrArg (Functor.singularCohomologyPullback Q (fiberInclusion f s) n).hom hv |>.trans
        (LinearMap.mem_ker.mp hx))
    let q : K ⟶ U := ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncGEπ (n : ℤ)).app K
    let π := (rationalHypercohomology S (n : ℤ)).map q
    have hU : U.IsGE (n : ℤ) := by
      change (((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncGE (n : ℤ)).obj K).IsGE (n : ℤ)
      infer_instance
    have hπ : π v = 0 := by
      apply upperDegreeGerm_injective s U (n : ℤ) heval
      rw [map_zero]
      have h := congrArg (fun a => H.map a) ((derivedGlobalGerm s).naturality q)
      rw [Functor.map_comp, Functor.map_comp] at h
      exact (ConcreteCategory.congr_hom h v).trans
        ((congrArg (H.map ((sheafStalk s).rightDerivedFunctorPlus.map q)).hom hg).trans (map_zero _))
    let B := hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)
    have hB : (lerayEdge f (n : ℤ)).hom (B.hom v) = 0 := by
      have e : B.inv (B.hom v) = v := ConcreteCategory.congr_hom B.hom_inv_id v
      exact (congrArg π.hom e).trans hπ
    obtain ⟨u, hu⟩ := (show B.hom v ∈ (lerayStepOne f (n : ℤ)).hom.range from
      (lerayStepOne_range_eq_ker_edge f (n : ℤ)).symm ▸ LinearMap.mem_ker.mpr hB)
    let a := (rationalHypercohomology S (n : ℤ)).map (lowerInclusion f (n : ℤ))
    have ha : a u = v := (ConcreteCategory.bijective_of_isIso B.hom).1 hu
    exact ⟨u, (congrArg E.hom.hom ha).trans hv⟩

/-- The geometric degree-five restriction kernel is exactly the image of
`H¹(S,R⁴ f_* ℚ)` under the explicit affine and local-system hypotheses. -/
theorem degreeOneToBetti_range_eq_fiberKernel {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (s : S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f)))
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U), U ≤ V ∧ Nonempty (ProductChart f s U hs))
    (heval : Function.Injective (evalGerm s ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 5).obj
      (upperDirectImage f 5))).hom) :
    LinearMap.range (degreeOneToBetti f I s h₅ h₆) = (Functor.singularCohomologyPullback Q (fiberInclusion f s) 5).hom.ker := by
  rw [← firstStepToBetti_range_eq_fiberKernel f I 5 s hbasis heval]
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨degreeOneToLower f h₅ h₆ a, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (degreeOneToLower f h₅ h₆).surjective a
    exact ⟨b, congrArg (firstStepToBetti f I 5 s).hom hb⟩

#print axioms firstStepToBetti_comp_fiberRestriction_zero
#print axioms firstStepToBetti_exists_neighborhood_restrict_zero
#print axioms bettiCompactLerayEdge_zero_neighborhood
#print axioms degreeOneToBetti_injective_and_restricts_zero
#print axioms firstStepToBetti_range_eq_fiberKernel
#print axioms degreeOneToBetti_range_eq_fiberKernel
#print axioms firstStepToBetti_range_iff_all_germs_zero

end

end Mumford.LerayFiberRestriction
