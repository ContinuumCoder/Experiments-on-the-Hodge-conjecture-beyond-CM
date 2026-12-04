import MumfordUpstream.RationalDirectImageOpenBaseChange
import MumfordUpstream.DerivedCompositeShift
import Mumford.LerayShiftTruncation

/-! # Degree shift in the parabolic Leray term -/

namespace MumfordUpstream.CurveParabolicLerayShift

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.LerayShiftTruncation
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveCompactParabolicLeray
open MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where
  map_add := by intros; rfl

local instance {S B : TopCat.{0}} (j : S ⟶ B) : (derivedRationalPushforward j).CommShift ℤ := by
  change (rationalSheafPushforward j).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := rationalHypercohomology X n
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev K {S : TopCat.{0}} (q : ℤ) (L : RationalSheaves S) :=
  (DerivedCategory.Plus.singleFunctor (RationalSheaves S) q).obj L

variable {S B : TopCat.{0}} (j : S ⟶ B) (q : ℤ) (L : RationalSheaves S)

private abbrev J := derivedRationalPushforward j

private theorem sectionsPushforward_commShift : NatTrans.CommShift (derivedSections_pushforwardIso j).hom ℤ := by
  let : (rationalSheafPushforward j).PreservesInjectiveObjects := rationalPushforward_preservesInjectives j
  exact MumfordUpstream.DerivedCompositeShift.rightDerivedCompositeComparison_commShift
    (rationalSheafPushforward j) (rationalGlobalSections B) (rationalGlobalSections S)
    (rationalGlobalSections_pushforwardIso j)

private theorem hypercohomology_pushforward_shift (n : ℤ) (K' : D S) :
    (H B 1).map (((J j).commShiftIso n).inv.app K') ≫ (hypercohomology_pushforwardIso j 1 (K'⟦n⟧)).hom ≫
      (hypercohomologyShiftIso S n 1 (n + 1) rfl).hom.app K' =
    (hypercohomologyShiftIso B n 1 (n + 1) rfl).hom.app ((J j).obj K') ≫
      (hypercohomology_pushforwardIso j (n + 1) K').hom := by
  let Γ := derivedRationalGlobalSections B
  let Γ' := derivedRationalGlobalSections S
  let θ := (derivedSections_pushforwardIso j).hom
  let : NatTrans.CommShift θ ℤ := sectionsPushforward_commShift j
  let e := ((J j).commShiftIso n).app K'
  let c₁ := Γ.map e.inv
  let c₂ := θ.app (K'⟦n⟧)
  let c₃ := (Γ'.commShiftIso n).hom.app K'
  let d₁ := (Γ.commShiftIso n).hom.app ((J j).obj K')
  let d₂ := θ.app K'
  have h : Γ.map e.hom ≫ d₁ ≫ d₂⟦n⟧' = c₂ ≫ c₃ := by
    simpa only [θ, e, c₂, c₃, d₁, d₂, Iso.app_hom, Functor.commShiftIso_comp_hom_app, Category.assoc] using
      NatTrans.shift_app_comm θ n K'
  have hc : c₁ ≫ c₂ ≫ c₃ = d₁ ≫ d₂⟦n⟧' := by
    rw [← h, ← Functor.map_comp_assoc, e.inv_hom_id, Γ.map_id, Category.id_comp]
  let F := DerivedCategory.Plus.homologyFunctor Coeff 1
  let F' := DerivedCategory.Plus.homologyFunctor Coeff (n + 1)
  let hδ := (DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso n 1 (n + 1) rfl
  let a : F.obj ((Γ.obj ((J j).obj K'))⟦n⟧) ⟶ F'.obj (Γ.obj ((J j).obj K')) := hδ.hom.app (Γ.obj ((J j).obj K'))
  let b : F.obj ((Γ'.obj K')⟦n⟧) ⟶ F'.obj (Γ'.obj K') := hδ.hom.app (Γ'.obj K')
  have hδ₂ : F.map (d₂⟦n⟧') ≫ b = a ≫ F'.map d₂ := hδ.hom.naturality d₂
  change F.map c₁ ≫ F.map c₂ ≫ (F.map c₃ ≫ b) = (F.map d₁ ≫ a) ≫ F'.map d₂
  have he : (c₁ ≫ c₂) ≫ c₃ = d₁ ≫ d₂⟦n⟧' := (Category.assoc _ _ _).trans hc
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc, hδ₂]
  simp only [Category.assoc]

private def imageShiftIso : ((J j).obj (K q L))⟦q⟧ ≅ (J j).obj (K 0 L) :=
  ((J j).commShiftIso q).symm.app (K q L) ≪≫
    (J j).mapIso (((DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso q 0 q (add_zero q)).app L)

/-- The change of degree on the open is obtained by shifting its actual
derived direct image on the compact base and applying the sections comparison. -/
def parabolicLayerCohomologyShiftIso : (H S (q + 1)).obj (K q L) ≅ rationalSheafCohomology S 1 L :=
  (hypercohomology_pushforwardIso j (q + 1) (K q L)).symm ≪≫
    ((hypercohomologyShiftIso B q 1 (q + 1) rfl).app ((J j).obj (K q L))).symm ≪≫
    (H B 1).mapIso (imageShiftIso j q L) ≪≫ hypercohomology_pushforwardIso j 1 (K 0 L)

/-- The transport through the compact base agrees with the ordinary
single-sheaf shift computed directly on the open. -/
theorem parabolicLayerCohomologyShiftIso_hom :
    (parabolicLayerCohomologyShiftIso j q L).hom =
      (hypercohomologyShiftIso S q 1 (q + 1) rfl).inv.app (K q L) ≫
        (H S 1).map (((DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso q 0 q (add_zero q)).hom.app L) := by
  let M := K q L
  let m := (((DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso q 0 q (add_zero q)).app L)
  let k := ((J j).commShiftIso q).app M
  let a := (hypercohomologyShiftIso B q 1 (q + 1) rfl).app ((J j).obj M)
  let b := (hypercohomologyShiftIso S q 1 (q + 1) rfl).app M
  let c := hypercohomology_pushforwardIso j (q + 1) M
  let d := hypercohomology_pushforwardIso j 1 (M⟦q⟧)
  let e := hypercohomology_pushforwardIso j 1 (K 0 L)
  let F := H B 1
  let G := H S 1
  have h₁ : F.map k.inv ≫ d.hom ≫ b.hom = a.hom ≫ c.hom := hypercohomology_pushforward_shift j q M
  have h₂ : F.map ((J j).map m.hom) ≫ e.hom = d.hom ≫ G.map m.hom := by
    let θ := (derivedSections_pushforwardIso j).hom
    let F' := DerivedCategory.Plus.homologyFunctor Coeff 1
    have h := congrArg F'.map (θ.naturality m.hom)
    change F'.map ((derivedRationalGlobalSections B).map ((J j).map m.hom) ≫ θ.app (K 0 L)) =
      F'.map (θ.app (M⟦q⟧) ≫ (derivedRationalGlobalSections S).map m.hom) at h
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  have h₃ : c.inv ≫ a.inv ≫ F.map k.inv ≫ d.hom = b.inv := by
    apply (cancel_mono b.hom).mp
    calc
      _ = c.inv ≫ a.inv ≫ (F.map k.inv ≫ d.hom ≫ b.hom) := by simp only [Category.assoc]
      _ = b.inv ≫ b.hom := by rw [h₁]; simp
  change c.inv ≫ a.inv ≫ F.map (k.inv ≫ (J j).map m.hom) ≫ e.hom = b.inv ≫ G.map m.hom
  rw [Functor.map_comp, Category.assoc, h₂]
  simpa only [Category.assoc] using congrArg (· ≫ G.map m.hom) h₃

private def parabolicLayerSourceShiftIso :
    (H B (q + 1)).obj (((t B).truncLE q).obj ((J j).obj (K q L))) ≅
      (H B 1).obj (((t B).truncLE 0).obj ((J j).obj (K 0 L))) :=
  firstStepShiftIso ((J j).obj (K q L)) q (q + 1) 1 rfl ≪≫
    (H B 1).mapIso (((t B).truncLE 0).mapIso (imageShiftIso j q L))

/-- The degree shift takes the parabolic layer inclusion to the native
inclusion in H¹ of the same coefficient sheaf. -/
theorem parabolicLayerInclusion_shift :
    (parabolicLayerSourceShiftIso j q L).hom ≫ parabolicInclusion j L =
      parabolicLayerInclusion j q (q + 1) (K q L) ≫ (parabolicLayerCohomologyShiftIso j q L).hom := by
  let A := (J j).obj (K q L)
  let B' := (J j).obj (K 0 L)
  let e := imageShiftIso j q L
  let i : ((t B).truncLE 0).obj (A⟦q⟧) ⟶ A⟦q⟧ := ((t B).truncLEι 0).app (A⟦q⟧)
  let i' : ((t B).truncLE 0).obj B' ⟶ B' := ((t B).truncLEι 0).app B'
  let f := (firstStepShiftIso A q (q + 1) 1 rfl).hom
  let p := (hypercohomologyShiftIso B q 1 (q + 1) rfl).inv.app A
  let u := hypercohomology_pushforwardIso j (q + 1) (K q L)
  let v := hypercohomology_pushforwardIso j 1 (K 0 L)
  let F := H B 1
  let T := (t B).truncLE 0
  have h₁ : T.map e.hom ≫ i' = i ≫ e.hom := ((t B).truncLEι 0).naturality e.hom
  have h₂ : f ≫ F.map i = firstStepInclusion A (q + 1) ≫ p :=
    firstStepShiftIso_inclusion A q (q + 1) 1 rfl
  change (f ≫ F.map (T.map e.hom)) ≫ F.map i' ≫ v.hom =
    (firstStepInclusion A (q + 1) ≫ u.hom) ≫ u.inv ≫ p ≫ F.map e.hom ≫ v.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp]
  simpa only [Category.assoc] using congrArg (fun k => k ≫ F.map e.hom ≫ v.hom) h₂

/-- The shifted image is the ordinary parabolic subspace in degree one. -/
theorem map_parabolicLayerImage_eq :
    (parabolicLayerInclusion j q (q + 1) (K q L)).hom.range.map
      (parabolicLayerCohomologyShiftIso j q L).hom.hom = parabolicImage j L := by
  let u := parabolicLayerSourceShiftIso j q L
  let v := parabolicLayerCohomologyShiftIso j q L
  let a := parabolicLayerInclusion j q (q + 1) (K q L)
  let b := parabolicInclusion j L
  have h : u.hom ≫ b = a ≫ v.hom := parabolicLayerInclusion_shift j q L
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨u.hom z, ConcreteCategory.congr_hom h z⟩
  · rintro ⟨z, rfl⟩
    refine ⟨a (u.inv z), ⟨u.inv z, rfl⟩, ?_⟩
    have he : u.hom (u.inv z) = z := ConcreteCategory.congr_hom u.inv_hom_id z
    have hh := ConcreteCategory.congr_hom h (u.inv z)
    change b (u.hom (u.inv z)) = v.hom (a (u.inv z)) at hh
    rw [he] at hh
    exact hh.symm

private theorem mem_parabolicH1_of_shiftedLayer
    (z : (H S (q + 1)).obj (K q L))
    (hz : z ∈ (parabolicLayerInclusion j q (q + 1) (K q L)).hom.range) :
    (parabolicLayerCohomologyShiftIso j q L).hom z ∈ parabolicImage j L := by
  rw [← map_parabolicLayerImage_eq j q L]
  exact ⟨z, hz, rfl⟩

/-- In degree five, the lower Leray contribution of a compact class
with zero open edge determines a parabolic class in H¹ of R⁴. -/
theorem compactKernel_mem_parabolicH1 {X B' : TopCat.{0}} (f : X ⟶ B') (V : Opens B')
    (r : directImageConstant f ⟶ ((t B').truncLE 4).obj (directImageConstant f))
    (hr : ((t B').truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    (x : (H B' 5).obj (directImageConstant f))
    (hx : lerayEdge (restrictedMap f V) 5
      ((hypercohomology_pushforwardIso (restrictedMap f V) 5
        (constantRationalComplex (TopCat.of ((Opens.map f).obj V)))).hom
        (compactToOpenLerayRestriction f V 5 x)) = 0) :
    let A := (Opens.toTopCat B').obj V
    let g := restrictedMap f V
    let F := directImageSheafFour g
    ∃ y : (H A 5).obj (((t A).truncLE 4).obj (directImageConstant g)),
      compactToOpenLerayRestriction f V 5 x = (H A 5).map (((t A).truncLEι 4).app (directImageConstant g)) y ∧
      (parabolicLayerCohomologyShiftIso V.inclusion' 4 F).hom ((H A 5).map (openLerayLayerFour f V) y) ∈
        parabolicImage V.inclusion' F := by
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicFour f V r hr x hx
  exact ⟨y, hy, mem_parabolicH1_of_shiftedLayer V.inclusion' 4 _ _ hp⟩

/-- Zero compact Leray edge gives the parabolic class in H¹ of the
fourth direct-image sheaf without a compact truncation retraction. -/
theorem compactKernel_mem_parabolicH1_of_zeroCompactEdge {X B' : TopCat.{0}}
    (f : X ⟶ B') (V : Opens B')
    (x : (H B' 5).obj (directImageConstant f))
    (hx : lerayEdge f 5
      ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom x) = 0) :
    let A := (Opens.toTopCat B').obj V
    let g := restrictedMap f V
    let F := directImageSheafFour g
    ∃ y : (H A 5).obj (((t A).truncLE 4).obj (directImageConstant g)),
      compactToOpenLerayRestriction f V 5 x = (H A 5).map (((t A).truncLEι 4).app (directImageConstant g)) y ∧
      (parabolicLayerCohomologyShiftIso V.inclusion' 4 F).hom ((H A 5).map (openLerayLayerFour f V) y) ∈
        parabolicImage V.inclusion' F := by
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicFour_of_zeroCompactEdge f V x hx
  exact ⟨y, hy, mem_parabolicH1_of_shiftedLayer V.inclusion' 4 _ _ hp⟩

#print axioms parabolicLayerInclusion_shift
#print axioms parabolicLayerCohomologyShiftIso_hom
#print axioms map_parabolicLayerImage_eq
#print axioms compactKernel_mem_parabolicH1
#print axioms compactKernel_mem_parabolicH1_of_zeroCompactEdge

end

end MumfordUpstream.CurveParabolicLerayShift
