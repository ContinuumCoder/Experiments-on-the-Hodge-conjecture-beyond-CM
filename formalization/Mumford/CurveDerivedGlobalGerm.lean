import Mumford.CurveDerivedStalk

/-!
# The native derived map from global sections to a stalk

Taking a germ induces a natural transformation of derived functors.
Since stalk is exact, the upper-degree edge of the direct image is the
only part that can contribute to the germ in a fixed degree.
-/

namespace Mumford.CurveDerivedGlobalGerm

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CochainComplex.Plus TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The actual stalk functor on rational sheaves. -/
abbrev sheafStalk {S : TopCat.{0}} (s : S) : RationalSheaves S ⥤ Coeff :=
  TopCat.Sheaf.forget Coeff S ⋙ TopCat.Presheaf.stalkFunctor Coeff s

/-- The ordinary natural map from global sections to their germs. -/
def globalGerm {S : TopCat.{0}} (s : S) : rationalGlobalSections S ⟶ sheafStalk s :=
  (rationalGlobalSections_topIso S).hom ≫
    { app := fun F => TopCat.Presheaf.germ F.1 ⊤ s (by trivial)
      naturality := fun _ _ g => (TopCat.Presheaf.stalkFunctor_map_germ ⊤ s (by trivial) g.1).symm }

/-- The ordinary germ applied in every degree of a bounded-below complex. -/
def cochainGlobalGerm {S : TopCat.{0}} (s : S) :
    (rationalGlobalSections S).mapCochainComplexPlus ⟶ (sheafStalk s).mapCochainComplexPlus := by
  let ι := CochainComplex.Plus.ι (RationalSheaves S)
  let F := rationalGlobalSections S
  let G := sheafStalk s
  let α : F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι Coeff ⟶
      G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι Coeff :=
    F.mapCochainComplexPlusCompι.hom ≫
      whiskerLeft ι (NatTrans.mapHomologicalComplex (globalGerm s) (.up ℤ)) ≫
      G.mapCochainComplexPlusCompι.inv
  exact ((CochainComplex.Plus.fullyFaithfulι Coeff).whiskeringRight (CochainComplex.Plus (RationalSheaves S))).preimage α

theorem cochainGlobalGerm_app_f {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S))
    (j : ℤ) : ((cochainGlobalGerm s).app K).hom.f j = (globalGerm s).app (K.obj.X j) := by
  let ι := CochainComplex.Plus.ι (RationalSheaves S)
  let F := rationalGlobalSections S
  let G := sheafStalk s
  let α : F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι Coeff ⟶
      G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι Coeff :=
    F.mapCochainComplexPlusCompι.hom ≫
      whiskerLeft ι (NatTrans.mapHomologicalComplex (globalGerm s) (.up ℤ)) ≫
      G.mapCochainComplexPlusCompι.inv
  let ff := (CochainComplex.Plus.fullyFaithfulι Coeff).whiskeringRight (CochainComplex.Plus (RationalSheaves S))
  have h := NatTrans.congr_app (ff.map_preimage α) K
  have q := congrArg (fun a => a.f j) h
  change ((cochainGlobalGerm s).app K).hom.f j = _ at q
  simp [α] at q
  exact q.trans (Category.comp_id _)

private abbrev presheafComplex {S : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaves S)) :
    CochainComplex (S.Presheaf Coeff) ℤ :=
  ((TopCat.Sheaf.forget Coeff S).mapHomologicalComplex (.up ℤ)).obj K.obj

private abbrev topEval (S : TopCat.{0}) : S.Presheaf Coeff ⥤ Coeff :=
  (evaluation (Opens S)ᵒᵖ Coeff).obj (op ⊤)

local instance (S : TopCat.{0}) : (topEval S).Additive where

local instance (S : TopCat.{0}) : PreservesFiniteLimits (topEval S) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ Coeff).obj (op ⊤)))

local instance (S : TopCat.{0}) : PreservesFiniteColimits (topEval S) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ Coeff).obj (op ⊤)))

local instance {S : TopCat.{0}} (s : S) : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Coeff s) := by
  let F : ((Opens S)ᵒᵖ ⥤ Coeff) ⥤ ((OpenNhds s)ᵒᵖ ⥤ Coeff) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion s).op
  exact comp_preservesFiniteLimits F (colim : ((OpenNhds s)ᵒᵖ ⥤ Coeff) ⥤ _)

private def topToStalk {S : TopCat.{0}} (s : S) : topEval S ⟶ TopCat.Presheaf.stalkFunctor Coeff s where
  app P := TopCat.Presheaf.germ P ⊤ s (by trivial)
  naturality _ _ g := (TopCat.Presheaf.stalkFunctor_map_germ ⊤ s (by trivial) g).symm

/-- On an ordinary bounded-below sheaf complex, cohomology of global
sections maps canonically to the global section of its cohomology presheaf. -/
def cochainGlobalHomologyIso {S : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaves S)) (n : ℤ) :
    ((rationalGlobalSections S).mapCochainComplexPlus.obj K).obj.homology n ≅
      ((presheafComplex K).homology n).obj (op ⊤) := by
  let E := (sheafSections (Opens.grothendieckTopology S) Coeff).obj (op ⊤)
  letI : E.Additive := ⟨by intros; rfl⟩
  let e : rationalGlobalSections S ≅ E := rationalGlobalSections_topIso S
  let Ktop := (NatIso.mapHomologicalComplex e (.up ℤ)).app K.obj
  exact HomologicalComplex.homologyMapIso Ktop n ≪≫ ((presheafComplex K).sc n).mapHomologyIso (topEval S)

/-- The stalk of the cohomology presheaf of the same ordinary model. -/
def cochainStalkHomologyIso {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S)) (n : ℤ) :
    ((sheafStalk s).mapCochainComplexPlus.obj K).obj.homology n ≅
      ((presheafComplex K).homology n).stalk s :=
  ((presheafComplex K).sc n).mapHomologyIso (TopCat.Presheaf.stalkFunctor Coeff s)

/-- The ordinary cochain germ takes cohomology classes to their actual
germs after the canonical comparison on the same cochain model. -/
theorem cochainGlobalGerm_homology {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S)) (n : ℤ) :
    HomologicalComplex.homologyMap ((cochainGlobalGerm s).app K).hom n ≫ (cochainStalkHomologyIso s K n).hom =
      (cochainGlobalHomologyIso K n).hom ≫ TopCat.Presheaf.germ ((presheafComplex K).homology n) ⊤ s (by trivial) := by
  let E := (sheafSections (Opens.grothendieckTopology S) Coeff).obj (op ⊤)
  letI : E.Additive := ⟨by intros; rfl⟩
  let e : rationalGlobalSections S ≅ E := rationalGlobalSections_topIso S
  let a := (NatIso.mapHomologicalComplex e (.up ℤ)).app K.obj
  let b := ((topToStalk s).mapHomologicalComplex (.up ℤ)).app (presheafComplex K)
  have w : ((cochainGlobalGerm s).app K).hom = a.hom ≫ b := by
    apply HomologicalComplex.Hom.ext
    funext j
    rw [cochainGlobalGerm_app_f]
    rfl
  rw [w, HomologicalComplex.homologyMap_comp]
  simp only [cochainGlobalHomologyIso, Iso.trans_hom, Category.assoc]
  congr 1
  change ShortComplex.homologyMap (((presheafComplex K).sc n).mapNatTrans (topToStalk s)) ≫ _ = _
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [cochainStalkHomologyIso, topToStalk, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The derived natural transformation from global sections to germs. -/
def derivedGlobalGerm {S : TopCat.{0}} (s : S) :
    derivedRationalGlobalSections S ⟶ (sheafStalk s).rightDerivedFunctorPlus := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus ⟶ (sheafStalk s).rightDerivedFunctorPlus
  exact Functor.rightDerivedNatTrans _ _ (rationalGlobalSections S).rightDerivedFunctorPlusUnit
    (sheafStalk s).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso (RationalSheaves S))
    (whiskerRight (cochainGlobalGerm s) DerivedCategory.Plus.Q)

/-- On a cochain model the canonical right-derived units intertwine the
derived germ with the termwise ordinary germ. -/
theorem derivedGlobalGerm_app_Q {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S)) :
    (rationalGlobalSections S).rightDerivedFunctorPlusUnit.app K ≫ (derivedGlobalGerm s).app
        (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((cochainGlobalGerm s).app K) ≫
        (sheafStalk s).rightDerivedFunctorPlusUnit.app K := by
  unfold derivedGlobalGerm
  exact Functor.rightDerivedNatTrans_app _ _ (rationalGlobalSections S).rightDerivedFunctorPlusUnit
    (sheafStalk s).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso (RationalSheaves S))
    (whiskerRight (cochainGlobalGerm s) DerivedCategory.Plus.Q) K

/-- In a fixed injective model, the derived germ is the genuine germ
from the top open of the section cohomology presheaf. -/
structure InjectiveGermDiagram {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S))
    (D : DerivedCategory.Plus (RationalSheaves S)) (n : ℤ) where
  sections : (rationalHypercohomology S n).obj D ≅ ((presheafComplex K).homology n).obj (op ⊤)
  stalk : (DerivedCategory.Plus.homologyFunctor Coeff n).obj
      ((sheafStalk s).rightDerivedFunctorPlus.obj D) ≅ ((presheafComplex K).homology n).stalk s
  commute : (DerivedCategory.Plus.homologyFunctor Coeff n).map ((derivedGlobalGerm s).app D) ≫ stalk.hom =
    sections.hom ≫ TopCat.Presheaf.germ ((presheafComplex K).homology n) ⊤ s (by trivial)

/-- The checked normalization of the derived germ on any actual
bounded-below injective model and its given comparison to the derived object. -/
def injectiveGermDiagram {S : TopCat.{0}} (s : S)
    (I : CochainComplex.Plus (InjectiveObject (RationalSheaves S)))
    (D : DerivedCategory.Plus (RationalSheaves S))
    (e : DerivedCategory.Plus.Q.obj ((InjectiveObject.ι (RationalSheaves S)).mapCochainComplexPlus.obj I) ≅ D)
    (n : ℤ) : InjectiveGermDiagram s ((InjectiveObject.ι (RationalSheaves S)).mapCochainComplexPlus.obj I) D n := by
  let K := (InjectiveObject.ι (RationalSheaves S)).mapCochainComplexPlus.obj I
  let Γ := rationalGlobalSections S
  let RΓ := Γ.rightDerivedFunctorPlus
  let T := sheafStalk s
  let RT := T.rightDerivedFunctorPlus
  let g := derivedGlobalGerm s
  let Q := DerivedCategory.Plus.Q (C := Coeff)
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  let k := (cochainGlobalGerm s).app K
  let uΓ := asIso (Γ.rightDerivedFunctorPlusUnit.app K) ≪≫ RΓ.mapIso e
  let uT := asIso (T.rightDerivedFunctorPlusUnit.app K) ≪≫ RT.mapIso e
  let hΓ := H.mapIso uΓ
  let hT := H.mapIso uT
  let eΓ := (DerivedCategory.homologyFunctorFactors Coeff n).app (Γ.mapCochainComplexPlus.obj K).obj
  let eT := (DerivedCategory.homologyFunctorFactors Coeff n).app (T.mapCochainComplexPlus.obj K).obj
  let CΓ := cochainGlobalHomologyIso K n
  let CT := cochainStalkHomologyIso s K n
  refine ⟨hΓ.symm ≪≫ eΓ ≪≫ CΓ, hT.symm ≪≫ eT ≪≫ CT, ?_⟩
  have h : uΓ.hom ≫ g.app D = Q.map k ≫ uT.hom := by
    change (Γ.rightDerivedFunctorPlusUnit.app K ≫ RΓ.map e.hom) ≫ g.app D =
      Q.map k ≫ (T.rightDerivedFunctorPlusUnit.app K ≫ RT.map e.hom)
    rw [Category.assoc, show RΓ.map e.hom ≫ g.app D = g.app (DerivedCategory.Plus.Q.obj K) ≫ RT.map e.hom from
      g.naturality e.hom, ← Category.assoc, derivedGlobalGerm_app_Q]
    simp only [Category.assoc]
    rfl
  have hh := congrArg (fun a => H.map a) h
  rw [Functor.map_comp, Functor.map_comp] at hh
  have hf := (DerivedCategory.homologyFunctorFactors Coeff n).hom.naturality k.hom
  change H.map (Q.map k) ≫ eT.hom = eΓ.hom ≫ HomologicalComplex.homologyMap k.hom n at hf
  apply (cancel_epi hΓ.hom).mp
  change hΓ.hom ≫ H.map (g.app D) ≫ hT.inv ≫ eT.hom ≫ CT.hom =
    hΓ.hom ≫ hΓ.inv ≫ eΓ.hom ≫ CΓ.hom ≫
      TopCat.Presheaf.germ ((presheafComplex K).homology n) ⊤ s (by trivial)
  rw [← Category.assoc hΓ.hom (H.map (g.app D)), show hΓ.hom ≫ H.map (g.app D) = H.map (Q.map k) ≫ hT.hom from hh]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (H.map (Q.map k)) eT.hom, hf]
  simp only [Category.assoc]
  congr 1
  exact cochainGlobalGerm_homology s K n

private theorem stalkUnit_isIso {S : TopCat.{0}} (s : S) (K : CochainComplex.Plus (RationalSheaves S)) :
    IsIso ((sheafStalk s).rightDerivedFunctorPlusUnit.app K) := by
  let F := sheafStalk s
  have hF : (CochainComplex.Plus.quasiIso (RationalSheaves S)).IsInvertedBy (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
    intro A B f hf
    change QuasiIso f.hom at hf
    change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f))
    apply Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Coeff)
    change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom)
    infer_instance
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit hF
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app K))

/-- The right-derived stalk has the same cohomology as the stalk of the
actual cohomology sheaf. -/
def derivedStalkCohomologyIso {S : TopCat.{0}} (s : S) (K : DerivedCategory.Plus (RationalSheaves S)) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Coeff n).obj (((sheafStalk s).rightDerivedFunctorPlus).obj K) ≅
      (sheafStalk s).obj ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).obj K) := by
  let F := sheafStalk s
  let Qs := DerivedCategory.Plus.Q (C := RationalSheaves S)
  have := Localization.essSurj Qs (CochainComplex.Plus.quasiIso (RationalSheaves S))
  let J := Qs.objPreimage K
  let e := Qs.objObjPreimageIso K
  let hU := stalkUnit_isIso s J
  let eR := asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  let HX := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n
  let HS := DerivedCategory.Plus.homologyFunctor Coeff n
  let L := (F.mapCochainComplexPlus.obj J).obj
  exact HS.mapIso eR.symm ≪≫ (DerivedCategory.homologyFunctorFactors Coeff n).app L ≪≫
    (J.obj.sc n).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app J.obj).symm ≪≫ F.mapIso (HX.mapIso e)

private abbrev gH {S : TopCat.{0}} (s : S) (n : ℤ) :=
  (sheafStalk s).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Coeff n

/-- The germ kills every cohomology class from a truncation below the
degree of the class. This is a native derived statement on the base,
independent of any identification of a stalk with an actual fiber. -/
theorem lowerTruncation_germ_zero {S : TopCat.{0}} (s : S) (K : DerivedCategory.Plus (RationalSheaves S))
    (n : ℤ) :
    (rationalHypercohomology S n).map (((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLTι n).app K) ≫
      (DerivedCategory.Plus.homologyFunctor Coeff n).map ((derivedGlobalGerm s).app K) = 0 := by
  let A := ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLT n).obj K
  let k := ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLTι n).app K
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  have hle : A.IsLE (n - 1) := by
    change (((DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)).truncLT n).obj K).IsLE (n - 1)
    infer_instance
  have hz : IsZero ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).obj A) :=
    DerivedCategory.Plus.isZero_homology_of_isLE A (n - 1) n (by omega)
  have hh : IsZero ((gH s n).obj A) := ((sheafStalk s).map_isZero hz).of_iso (derivedStalkCohomologyIso s A n)
  have hu : (gH s n).map k = 0 := hh.eq_of_src _ _
  have hnat := congrArg (fun g => H.map g) ((derivedGlobalGerm s).naturality k)
  rw [Functor.map_comp, Functor.map_comp] at hnat
  change (rationalHypercohomology S n).map k ≫ H.map ((derivedGlobalGerm s).app K) = 0
  calc
    _ = H.map ((derivedGlobalGerm s).app A) ≫ (gH s n).map k := hnat
    _ = 0 := by rw [hu, comp_zero]

/-- A total-space class gives a native derived germ through the genuine
derived-sections comparison for the direct image. -/
def totalDerivedGerm {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℤ) :
    rationalSheafCohomology X n (constantRationalSheaf X) ⟶ (gH s n).obj (directImageConstant f) :=
  (hypercohomology_pushforwardIso f n (constantRationalComplex X)).inv ≫
    (DerivedCategory.Plus.homologyFunctor Coeff n).map ((derivedGlobalGerm s).app (directImageConstant f))

/-- The kernel of the native Leray edge lies in the kernel of every
derived germ, by naturality of the global-to-stalk map. -/
theorem lerayEdge_kernel_le_derivedGerm_kernel {X S : TopCat.{0}} (f : X ⟶ S) (s : S) (n : ℤ) :
    (lerayEdge f n).hom.ker ≤ (totalDerivedGerm f s n).hom.ker := by
  have h : lerayStepOne f n ≫ totalDerivedGerm f s n = 0 := by
    unfold lerayStepOne totalDerivedGerm
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      lowerTruncation_germ_zero s (directImageConstant f) n
  rw [← lerayStepOne_range_eq_ker_edge]
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  apply LinearMap.mem_ker.mpr
  change (lerayStepOne f n ≫ totalDerivedGerm f s n) a = 0
  rw [h]
  rfl

#print axioms derivedGlobalGerm_app_Q
#print axioms injectiveGermDiagram
#print axioms derivedStalkCohomologyIso
#print axioms lowerTruncation_germ_zero
#print axioms lerayEdge_kernel_le_derivedGerm_kernel

end

end Mumford.CurveDerivedGlobalGerm
