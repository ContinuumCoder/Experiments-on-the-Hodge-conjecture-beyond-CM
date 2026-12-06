import MumfordUpstream.FamilyBettiPullbackH4

/-! The stalk of family pullback is ordinary pullback on the geometric
fibre in the same Betti normalization. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveSurfacePresheafNormalization
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient MumfordUpstream.CurveSurfaceBettiSheafComparison
open MumfordUpstream.CurveSurfaceDerivedPresheafModel
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev eNat := ComplexShape.embeddingUpNat
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q

local instance familyFibreDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance familyFibreSheafification (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev Sh (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4
private abbrev Hc := HomologicalComplex.homologyFunctor R (.up ℤ) 4
private abbrev T {S : TopCat.{0}} (s : S) := stalkFunctor R s
private abbrev ST {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ T s

private abbrev Ev {S : TopCat.{0}} (U : Opens S) := Stalk.presheafSectionFunctor (R := ℚ) U
private abbrev EvZ {S : TopCat.{0}} (U : Opens S) := (Ev U).mapHomologicalComplex (.up ℤ)
local instance familyFibreEvalAdditive {S : TopCat.{0}} (U : Opens S) : (Ev U).Additive where map_add := rfl
local instance familyFibreEvalZero {S : TopCat.{0}} (U : Opens S) : (Ev U).PreservesZeroMorphisms where map_zero _ _ := rfl

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X) (w : a ≫ f = g)

/-- Ordinary Betti pullback on each literal inverse image. -/
def familyBettiPresheafCohomology (n : ℕ) : fiberBettiPresheaf f n ⟶ fiberBettiPresheaf g n where
  app U := PB (mapOnPreimages a w U.unop) n
  naturality U V r := by
    let ix := (Opens.toTopCat X).map ((Opens.map f).map r.unop)
    let iy := (Opens.toTopCat Y).map ((Opens.map g).map r.unop)
    let u := mapOnPreimages a w V.unop
    let v := mapOnPreimages a w U.unop
    change PB ix n ≫ PB u n = PB v n ≫ PB iy n
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp,
      mapOnPreimages_naturality a w r.unop]

/-- The actual map induced between the two fibres over the same point. -/
def familyFibreMap (s : S) : fiberSpace g s ⟶ fiberSpace f s := by
  let u : fiberSpace g s → fiberSpace f s := fun y => ⟨a y.val, by
    have h : f (a y.val) = g y.val := congrArg (fun p : Y ⟶ S => p y.val) w
    exact h.trans y.property⟩
  exact TopCat.ofHom ⟨u, (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem familyBettiStalk_restrict_fibre (n : ℕ) (s : S) :
    (T s).map (familyBettiPresheafCohomology a w n) ≫ stalkToFiberBetti g s n =
      stalkToFiberBetti f s n ≫ PB (familyFibreMap a w s) n := by
  let η := familyBettiPresheafCohomology a w n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  obtain ⟨U,hs,b,rfl⟩ := (fiberBettiPresheaf f n).exists_germ_eq c
  simp only [ConcreteCategory.comp_apply]
  change stalkToFiberBetti g s n (((T s).map η) ((fiberBettiPresheaf f n).germ U s hs b)) = _
  rw [stalkFunctor_map_germ_apply U s hs η b]
  have hG := ConcreteCategory.congr_hom (germ_stalkToFiberBetti g s n U hs) (η.app (op U) b)
  change stalkToFiberBetti g s n ((fiberBettiPresheaf g n).germ U s hs (η.app (op U) b)) = _ at hG
  have hF := ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s n U hs) b
  change stalkToFiberBetti f s n ((fiberBettiPresheaf f n).germ U s hs b) = _ at hF
  have hf : fiberToOpen g s U hs ≫ mapOnPreimages a w U =
      familyFibreMap a w s ≫ fiberToOpen f s U hs := by ext y; rfl
  have hcomp : PB (fiberToOpen g s U hs) n (PB (mapOnPreimages a w U) n b) =
      PB (familyFibreMap a w s) n (PB (fiberToOpen f s U hs) n b) := by
    simpa only [Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (congrArg (fun k => PB k n) hf) b
  exact hG.trans (hcomp.trans (congrArg (PB (familyFibreMap a w s) n) hF.symm))

private theorem familyBettiPresheaf_homology_four :
    homologyMap (extendMap (familyBettiPresheafPullback a w) eNat) 4 ≫ (targetBettiPresheafIso g).hom =
    (targetBettiPresheafIso f).hom ≫ familyBettiPresheafCohomology a w 4 := by
  let p := familyBettiPresheafPullback a w
  let M := extendMap p eNat
  apply NatTrans.ext
  funext U
  let V := U.unop
  let evalF := (((bettiPresheafComplex f).extend eNat).sc 4).mapHomologyIso (Ev V)
  let evalG := (((bettiPresheafComplex g).extend eNat).sc 4).mapHomologyIso (Ev V)
  let eF := mapExtendCanonicalIso (Ev V) (bettiPresheafComplex f) eNat
  let eG := mapExtendCanonicalIso (Ev V) (bettiPresheafComplex g) eNat
  let iF := (K (TopCat.of ((Opens.map f).obj V))).extendHomologyIso eNat (rfl : eNat.f 4 = (4 : ℤ))
  let iG := (K (TopCat.of ((Opens.map g).obj V))).extendHomologyIso eNat (rfl : eNat.f 4 = (4 : ℤ))
  let u := Functor.singularPullback Q (mapOnPreimages a w V)
  have hEval : Hc.map ((EvZ V).map M) ≫ evalG.hom =
      evalF.hom ≫ (homologyMap M 4).app U :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map M) (Ev V)
  have hE : (EvZ V).map M ≫ eG.hom = eF.hom ≫ extendMap u eNat := by
    exact mapExtendCanonicalIso_naturality (Ev V) (bettiPresheafComplex f) eNat p
  have hF := congrArg Hc.map hE
  rw [Functor.map_comp, Functor.map_comp] at hF
  change (homologyMap M 4).app U ≫ evalG.inv ≫ Hc.map eG.hom ≫ iG.hom =
    evalF.inv ≫ Hc.map eF.hom ≫ iF.hom ≫ homologyMap u 4
  rw [← cancel_epi evalF.hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hEval, evalG.hom_inv_id_assoc, reassoc_of% hF]
  exact congrArg (Hc.map eF.hom ≫ ·) (extendHomologyIso_hom_naturality u eNat (rfl : eNat.f 4 = (4 : ℤ)))

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

private theorem familyDerivedPullback_bettiSheaf :
    (H S).map (familyDerivedPullback a w I J) ≫ (targetBettiSheafIso g J).hom =
      (targetBettiSheafIso f I).hom ≫ (Sh S).map (familyBettiPresheafCohomology a w 4) := by
  let p := familyBettiPresheafCohomology a w 4
  let h := familyDerivedPullback_presheafModel a w I J
  let h' := familyBettiPresheaf_homology_four a w
  change (H S).map (familyDerivedPullback a w I J) ≫
      ((targetPresheafIso g J).hom ≫ (Sh S).map (targetBettiPresheafIso g).hom) =
    ((targetPresheafIso f I).hom ≫ (Sh S).map (targetBettiPresheafIso f).hom) ≫ (Sh S).map p
  rw [reassoc_of% h, ← Functor.map_comp, h', Functor.map_comp, Category.assoc]

/-- The morphism in degree four agrees on stalks with the actual pullback
from the geometric fibre to the geometric test fibre. -/
theorem familyDerivedPullback_restrict_fibre (s : S) :
    (ST s).map ((H S).map (familyDerivedPullback a w I J)) ≫ derivedStalkToFiberBetti g J 4 s =
      derivedStalkToFiberBetti f I 4 s ≫ PB (familyFibreMap a w s) 4 := by
  rw [← targetToFibre_eq_derivedStalkToFiberBetti g J s, ← targetToFibre_eq_derivedStalkToFiberBetti f I s]
  let p := familyBettiPresheafCohomology a w 4
  let A := (targetBettiSheafIso f I).hom
  let B := (targetBettiSheafIso g J).hom
  let d := (H S).map (familyDerivedPullback a w I J)
  let η (P : S.Presheaf R) := @asIso _ _ _ _ ((T s).map (toSheafify (Opens.grothendieckTopology S) P))
    (stalkFunctor_map_unit_toSheafify_isIso (X := S) s R P)
  let e := η (fiberBettiPresheaf f 4)
  let e' := η (fiberBettiPresheaf g 4)
  let b : (T s).obj (CategoryTheory.sheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf f 4)) ⟶
      (T s).obj (CategoryTheory.sheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf g 4)) :=
    (ST s).map ((Sh S).map p)
  have hn : (T s).map p ≫ e'.hom = e.hom ≫ b := by
    change (T s).map p ≫ (T s).map (toSheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf g 4)) =
      (T s).map (toSheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf f 4)) ≫
        (T s).map (sheafifyMap (Opens.grothendieckTopology S) p)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (T s).map (toSheafify_naturality (Opens.grothendieckTopology S) p)
  have he : b ≫ e'.inv = e.inv ≫ (T s).map p := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, e'.inv_hom_id, Category.comp_id, Category.assoc, hn, e.inv_hom_id_assoc]
  have h := familyDerivedPullback_bettiSheaf a w I J
  change d ≫ B = A ≫ (Sh S).map p at h
  have h₀ : (ST s).map d ≫ (ST s).map B = (ST s).map A ≫ b := by
    change (ST s).map d ≫ (ST s).map B = (ST s).map A ≫ (ST s).map ((Sh S).map p)
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  let a₀ : (ST s).obj ((H S).obj (directImageConstant f)) ⟶
      (T s).obj (CategoryTheory.sheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf f 4)) := (ST s).map A
  let b₀ : (ST s).obj ((H S).obj (directImageConstant g)) ⟶
      (T s).obj (CategoryTheory.sheafify (Opens.grothendieckTopology S) (fiberBettiPresheaf g 4)) := (ST s).map B
  let d₀ : (ST s).obj ((H S).obj (directImageConstant f)) ⟶
      (ST s).obj ((H S).obj (directImageConstant g)) := (ST s).map d
  let x₀ : (T s).obj (fiberBettiPresheaf f 4) ⟶ Basic.singularCohomology Q (fiberSpace f s) 4 :=
    stalkToFiberBetti f s 4
  let y₀ : (T s).obj (fiberBettiPresheaf g 4) ⟶ Basic.singularCohomology Q (fiberSpace g s) 4 :=
    stalkToFiberBetti g s 4
  let j := PB (familyFibreMap a w s) 4
  have hp : (T s).map p ≫ y₀ = x₀ ≫ j := familyBettiStalk_restrict_fibre a w 4 s
  change d₀ ≫ b₀ = a₀ ≫ b at h₀
  change d₀ ≫ (b₀ ≫ e'.inv ≫ y₀) = (a₀ ≫ e.inv ≫ x₀) ≫ j
  calc
    _ = (d₀ ≫ b₀) ≫ (e'.inv ≫ y₀) := (Category.assoc _ _ _).symm
    _ = (a₀ ≫ b) ≫ (e'.inv ≫ y₀) := congrArg (· ≫ (e'.inv ≫ y₀)) h₀
    _ = a₀ ≫ ((b ≫ e'.inv) ≫ y₀) := by simp only [Category.assoc]
    _ = a₀ ≫ ((e.inv ≫ (T s).map p) ≫ y₀) := congrArg (fun k => a₀ ≫ (k ≫ y₀)) he
    _ = a₀ ≫ e.inv ≫ ((T s).map p ≫ y₀) := by simp only [Category.assoc]
    _ = a₀ ≫ e.inv ≫ (x₀ ≫ j) := congrArg (fun k => a₀ ≫ e.inv ≫ k) hp
    _ = _ := by simp only [Category.assoc]

#print axioms familyDerivedPullback_restrict_fibre

end

end MumfordUpstream.FamilyBettiPullback
