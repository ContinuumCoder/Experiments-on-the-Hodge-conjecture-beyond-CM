import Mumford.RationalLerayEdgeNaturality

/-! # The affine Leray quotient with a single-degree source -/

namespace MumfordUpstream.CurvePureLerayLayer

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.LeraySingleLayer
open Mumford.SingleDegreeNormalization Mumford.RationalLerayEdgeNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)

/-- The (q)-slice map of a pure complex is the lower-truncation
inclusion followed by the normalized single-degree isomorphism. -/
theorem pureLeraySlice {S : TopCat.{0}} (q : ℤ) (K : D S) [K.IsLE q] [K.IsGE q] :
    let L := ((t S).truncLT (q + 1)).obj K
    ((t S).truncGEπ q).app L ≫ (sliceSingleIso q).hom.app K =
      ((t S).truncLTι (q + 1)).app K ≫ (singleDegreeIso K q).hom := by
  let L := ((t S).truncLT (q + 1)).obj K
  let U := ((t S).truncGE q).obj L
  let i : L ⟶ K := ((t S).truncLTι (q + 1)).app K
  let p : L ⟶ U := ((t S).truncGEπ q).app L
  let Hq := h S q
  let Sq := s S q
  let c := (sliceCohomologyIso q).app K
  let : IsIso i := ((t S).isLE_iff_isIso_truncLTι_app q (q + 1) rfl K).mp inferInstance
  let : L.IsGE q := (t S).isGE_of_iso (asIso i).symm q
  let : L.IsLE q := (t S).isLE_of_iso (asIso i).symm q
  let : IsIso p := ((t S).isGE_iff_isIso_truncGEπ_app q L).mp inferInstance
  let : U.IsLE q := (t S).isLE_of_iso (asIso p) q
  let : U.IsGE q := by dsimp [U]; infer_instance
  have hc : Hq.map p ≫ c.hom = Hq.map i := sliceCohomologyIso_comp q K
  change p ≫ (singleDegreeIso U q).hom ≫ Sq.map c.hom = i ≫ (singleDegreeIso K q).hom
  rw [← Category.assoc, singleDegreeIso_natural q p, Category.assoc, ← Sq.map_comp, hc,
    ← singleDegreeIso_natural q i]

/-- After a single-degree source the Leray action is ordinary degree-one
cohomology of the morphism induced on the coefficient sheaves. -/
theorem placedMap_firstLeray {S : TopCat.{0}} (q : ℤ) (M : RationalSheaves S) (K : D S)
    (u : (s S q).obj M ⟶ K) :
    let J := (s S q).obj M
    let c := (singleCohomologyIso (RationalSheaves S) q).app M
    let A := (H S (q + 1)).map (((t S).truncLT (q + 1)).map u)
    A ≫ (firstStepToDegreeOne S q).app K =
      firstStepInclusion J (q + 1) ≫ (placedCohomologyIso S q (q + 1) 1 (by omega)).hom.app M ≫
        sheafCohomologyMap (c.inv ≫ (h S q).map u) 1 := by
  let J := (s S q).obj M
  let c := (singleCohomologyIso (RationalSheaves S) q).app M
  let G := H S (q + 1)
  let z := placedCohomologyIso S q (q + 1) 1 (by omega)
  let F := s S 0 ⋙ H S 1
  let i := ((t S).truncLTι (q + 1)).app J
  have hd : (singleDegreeIso J q).hom = (s S q).map c.inv := by
    let n := (singleCohomologyIso (RationalSheaves S) q).hom
    have he := singleDegreeIso_homology_normalized J q
    let v := (singleDegreeIso J q).hom ≫ (s S q).map c.hom
    have hv : (h S q).map v = 𝟙 _ := by
      change (h S q).map ((singleDegreeIso J q).hom ≫ (s S q).map c.hom) = _
      rw [Functor.map_comp]
      have hn := n.naturality c.hom
      change (h S q).map ((s S q).map c.hom) ≫ c.hom = n.app ((h S q).obj J) ≫ c.hom at hn
      apply (cancel_mono c.hom).mp
      rw [Category.assoc, hn, ← Category.assoc, he, Category.id_comp]
    have hv' : v = 𝟙 _ := by
      apply (cancel_mono (singleDegreeIso J q).hom).mp
      have hnat : v ≫ (singleDegreeIso J q).hom = (singleDegreeIso J q).hom ≫ (s S q).map ((h S q).map v) :=
        singleDegreeIso_natural q v
      rw [hnat, hv, (s S q).map_id, Category.comp_id, Category.id_comp]
    apply (cancel_mono ((s S q).mapIso c).hom).mp
    change v = ((s S q).mapIso c).inv ≫ ((s S q).mapIso c).hom
    exact hv'.trans ((s S q).mapIso c).inv_hom_id.symm
  have ht : (firstStepToDegreeOne S q).app J = G.map i ≫
      G.map ((s S q).map c.inv) ≫ z.hom.app ((h S q).obj J) := by
    let L := ((t S).truncLT (q + 1)).obj J
    let p := ((t S).truncGEπ q).app L
    let b := (sliceSingleIso q).hom.app J
    have ht₀ : (firstStepToDegreeOne S q).app J = G.map p ≫ G.map b ≫ z.hom.app ((h S q).obj J) := by
      simp only [firstStepToDegreeOne, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Category.id_comp]
      rfl
    have hp := pureLeraySlice q J
    change p ≫ b = i ≫ (singleDegreeIso J q).hom at hp
    rw [ht₀, ← G.map_comp_assoc, hp, hd, G.map_comp_assoc]
  have hn : G.map ((s S q).map c.inv) ≫ z.hom.app ((h S q).obj J) = z.hom.app M ≫ F.map c.inv :=
    z.hom.naturality c.inv
  dsimp only
  rw [firstStepToDegreeOne_natural q u, ht]
  change (G.map i ≫ G.map ((s S q).map c.inv) ≫ z.hom.app ((h S q).obj J)) ≫ F.map ((h S q).map u) =
    G.map i ≫ z.hom.app M ≫ F.map (c.inv ≫ (h S q).map u)
  simp only [Category.assoc, reassoc_of% hn, Functor.map_comp]

#print axioms pureLeraySlice
#print axioms placedMap_firstLeray

end

end MumfordUpstream.CurvePureLerayLayer
