import MumfordUpstream.RationalOpenCochainComparison
import MumfordUpstream.CurveCompactParabolicLeray
import Mumford.CurveDerivedPushforward
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction
import OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs

/-! # Open base change for the actual rational derived direct image -/

namespace MumfordUpstream.RationalDirectImageOpenBaseChange

open CategoryTheory Limits Functor Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveCompactParabolicLeray
open OAI.AlgebraicTopology OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where
  map_add := by intros; rfl

private abbrev opTop {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

/-- The ordinary restriction to a genuine open subspace. -/
abbrev openRestriction {X : TopCat.{0}} (U : Opens X) := U.isOpenEmbedding.sheafPullback Coeff

local instance {X : TopCat.{0}} (U : Opens X) : (openRestriction U).Additive where
  map_add := by intros; rfl

local instance {X : TopCat.{0}} (U : Opens X) : PreservesFiniteLimits (openRestriction U) := by
  let R := openRestriction U
  let F := sheafToPresheaf (Opens.grothendieckTopology (opTop U)) Coeff
  let G := sheafToPresheaf (Opens.grothendieckTopology X) Coeff
  let E := (Functor.whiskeringLeft _ _ Coeff).obj U.isOpenEmbedding.functor.op
  have : PreservesFiniteLimits (R ⋙ F) := by
    change PreservesFiniteLimits (G ⋙ E)
    exact comp_preservesFiniteLimits G E
  constructor
  intro J _ _
  let hF : ReflectsLimitsOfShape J F := inferInstance
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _ R F inferInstance hF

local instance {X : TopCat.{0}} (U : Opens X) : PreservesFiniteColimits (openRestriction U) :=
  preservesFiniteColimits_of_natIso (U.isOpenEmbedding.sheafPullbackIso Coeff)

/-- The actual open restriction is left adjoint to open direct image. -/
def openRestrictionAdjunction {X : TopCat.{0}} (U : Opens X) :
    openRestriction U ⊣ rationalSheafPushforward U.inclusion' := by
  exact OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech.restrictPushforwardAdjunction
    Coeff U.isOpenEmbedding

/-- Open restriction takes the actual rational constant sheaf to the constants. -/
def openRestrictionConstantIso {X : TopCat.{0}} (U : Opens X) :
    (openRestriction U).obj (constantRationalSheaf X) ≅ constantRationalSheaf (opTop U) :=
  let a := constantSheafΓAdj (Opens.grothendieckTopology X) Coeff
  let b := constantSheafΓAdj (Opens.grothendieckTopology (opTop U)) Coeff
  (((a.comp (openRestrictionAdjunction U)).ofNatIsoRight
    (rationalGlobalSections_pushforwardIso U.inclusion')).leftAdjointUniq b).app (ModuleCat.of ℚ ℚ)

private theorem restrict_isFlasque {X : TopCat.{0}} (U : Opens X) (F : RationalSheaves X) [F.IsFlasque] :
    ((openRestriction U).obj F).IsFlasque where
  epi i := by
    change Epi (F.obj.map _)
    infer_instance

private theorem pushforward_quasiIso_of_flasque {X S : TopCat.{0}} (f : X ⟶ S)
    {I J : CochainComplex (RationalSheaves X) ℤ} (v : I ⟶ J) [QuasiIso v]
    (a b : ℤ) [I.IsStrictlyGE a] [J.IsStrictlyGE b]
    (hI : ∀ i, (I.X i).IsFlasque) (hJ : ∀ i, (J.X i).IsFlasque) :
    QuasiIso (((rationalSheafPushforward f).mapHomologicalComplex (.up ℤ)).map v) := by
  let F := rationalSheafForget X
  let E := rationalSheafForget S
  let w := (F.mapHomologicalComplex (.up ℤ)).map v
  let : QuasiIso w := HomologicalComplex.quasiIso_map_of_preservesHomology v F
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ E).mp
  change QuasiIso (((TopCat.Sheaf.pushforward Ab f).mapHomologicalComplex (.up ℤ)).map w)
  apply Sheaf.CohomologyStalkIs.TopCat.quasiIso_of_cofinal_section_quasiIso S
  intro x V hx
  refine ⟨V, le_rfl, hx, ?_⟩
  apply Support.FlasqueComparison.TopCat.Sheaf.supportEvaluation_map_quasiIso_of_flasque X
    ((Opens.map f).obj V) w a b
  · intro n
    let := hI n
    exact rationalSheafForget_isFlasque (I.X n)
  · intro n
    let := hJ n
    exact rationalSheafForget_isFlasque (J.X n)

private theorem pushforwardUnit_isIso_of_flasque {X S : TopCat.{0}} (f : X ⟶ S)
    (I : CochainComplex.Plus (RationalSheaves X)) (a : ℤ) [I.obj.IsStrictlyGE a]
    (hI : ∀ n, (I.obj.X n).IsFlasque) : IsIso ((rationalSheafPushforward f).rightDerivedFunctorPlusUnit.app I) := by
  let F := rationalSheafPushforward f
  obtain ⟨L, hL, v, hv⟩ := CochainComplex.Plus.exists_quasiIso_injective I a
  let : L.obj.IsStrictlyGE a := hL
  let J := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj L
  let : J.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj L.obj) a
    infer_instance
  let : QuasiIso v.hom := hv
  have hJ (n : ℤ) : (J.obj.X n).IsFlasque := by
    let : Injective (J.obj.X n) := (L.obj.X n).property
    exact Mumford.RationalOpenCochainComparison.injective_isFlasque _
  have hmap : QuasiIso (F.mapCochainComplexPlus.map v).hom :=
    pushforward_quasiIso_of_flasque f v.hom a a hI hJ
  let p := DerivedCategory.Plus.Q (C := RationalSheaves X)
  let q := DerivedCategory.Plus.Q (C := RationalSheaves S)
  let : IsIso (p.map v) := Localization.inverts p (CochainComplex.Plus.quasiIso _) v hv
  let : IsIso (q.map (F.mapCochainComplexPlus.map v)) := Localization.inverts q
    (CochainComplex.Plus.quasiIso _) (F.mapCochainComplexPlus.map v) hmap
  let : IsIso (F.rightDerivedFunctorPlusUnit.app J) := inferInstance
  have he := F.rightDerivedFunctorPlusUnit.naturality v
  change q.map (F.mapCochainComplexPlus.map v) ≫ F.rightDerivedFunctorPlusUnit.app J =
    F.rightDerivedFunctorPlusUnit.app I ≫ F.rightDerivedFunctorPlus.map (p.map v) at he
  have : IsIso (F.rightDerivedFunctorPlusUnit.app I ≫ F.rightDerivedFunctorPlus.map (p.map v)) := by
    rw [← he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (p.map v))

variable {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S)

private abbrev sourceOpen := (Opens.map f).obj V

/-- The geometrically restricted map over the open `V`. -/
def restrictedMap : opTop (sourceOpen f V) ⟶ opTop V :=
  TopCat.ofHom ⟨fun x => ⟨f x.val, x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem preimage_open_image (W : Opens (opTop V)) :
    (Opens.map f).obj (V.isOpenEmbedding.functor.obj W) =
      (sourceOpen f V).isOpenEmbedding.functor.obj ((Opens.map (restrictedMap f V)).obj W) := by
  ext x
  constructor
  · rintro ⟨s, hs, he⟩
    let y : sourceOpen f V := ⟨x, show f x ∈ V from he ▸ s.property⟩
    refine ⟨y, ?_, rfl⟩
    change restrictedMap f V y ∈ W
    exact (Subtype.ext he : s = restrictedMap f V y) ▸ hs
  · rintro ⟨y, hy, rfl⟩
    exact ⟨restrictedMap f V y, hy, rfl⟩

/-- The comparison is induced by literal inverse images of opens. -/
def ordinaryOpenBaseChangeIso : rationalSheafPushforward f ⋙ openRestriction V ≅
    openRestriction (sourceOpen f V) ⋙ rationalSheafPushforward (restrictedMap f V) :=
  NatIso.ofComponents (fun F => by
    let h : ((rationalSheafPushforward f ⋙ openRestriction V).obj F).obj ≅
        ((openRestriction (sourceOpen f V) ⋙ rationalSheafPushforward (restrictedMap f V)).obj F).obj :=
      NatIso.ofComponents (fun W => F.obj.mapIso (eqToIso (congrArg op (preimage_open_image f V W.unop)))) (by
        intro W W' a
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1)
    exact ⟨⟨h.hom⟩, ⟨h.inv⟩, Sheaf.hom_ext_iff.mpr h.hom_inv_id, Sheaf.hom_ext_iff.mpr h.inv_hom_id⟩)
    (by
      intro F G a
      apply Sheaf.hom_ext_iff.mpr
      ext W : 2
      exact (a.hom.naturality _).symm)

private abbrev A := openRestriction (sourceOpen f V)
private abbrev B := rationalSheafPushforward (restrictedMap f V)

private def compositionAfterRestrictionUnit : ((A f V) ⋙ (B f V)).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
    DerivedCategory.Plus.Q ⋙ ((A f V).rightDerivedFunctorPlus ⋙ (B f V).rightDerivedFunctorPlus) := by
  let e : (A f V ⋙ B f V).mapCochainComplexPlus ≅
      (A f V).mapCochainComplexPlus ⋙ (B f V).mapCochainComplexPlus := Iso.refl _
  exact (isoWhiskerRight e _).hom ≫ (Functor.associator _ _ _).hom ≫ whiskerLeft _ (B f V).rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight (A f V).rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

private instance : ((A f V).rightDerivedFunctorPlus ⋙ (B f V).rightDerivedFunctorPlus).IsRightDerivedFunctor
    (compositionAfterRestrictionUnit f V) (CochainComplex.Plus.quasiIso (RationalSheaves X)) := by
  let U := sourceOpen f V
  let A := openRestriction U
  let B := rationalSheafPushforward (restrictedMap f V)
  exact (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (A ⋙ B)).isRightDerivedFunctor_of_isIso
    (compositionAfterRestrictionUnit f V)
    (by
      intro L
      let I := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj L
      let J := A.mapCochainComplexPlus.obj I
      have hJ (n : ℤ) : (J.obj.X n).IsFlasque := by
        let : Injective (I.obj.X n) := (L.obj.X n).property
        let : (I.obj.X n).IsFlasque := Mumford.RationalOpenCochainComparison.injective_isFlasque _
        exact restrict_isFlasque U (I.obj.X n)
      have hStrict : J.obj.IsStrictlyGE (Classical.choose J.property) := Classical.choose_spec J.property
      have hIso : IsIso (B.rightDerivedFunctorPlusUnit.app J) :=
        pushforwardUnit_isIso_of_flasque (restrictedMap f V) J (Classical.choose J.property) hJ
      have hI : IsIso (A.rightDerivedFunctorPlusUnit.app I) := isIso_rightDerivedUnit_of_exact A _
      dsimp [compositionAfterRestrictionUnit]
      infer_instance)

private def derivedCompositionAfterRestrictionIso :
    (A f V ⋙ B f V).rightDerivedFunctorPlus ≅ (A f V).rightDerivedFunctorPlus ⋙ (B f V).rightDerivedFunctorPlus :=
  Functor.rightDerivedUnique _ _ (A f V ⋙ B f V).rightDerivedFunctorPlusUnit
    (compositionAfterRestrictionUnit f V) (CochainComplex.Plus.quasiIso _)

private theorem derivedCompositionAfterRestrictionIso_unit (K : CochainComplex.Plus (RationalSheaves X)) :
    ((A f V ⋙ B f V).rightDerivedFunctorPlusUnit.app K) ≫
      (derivedCompositionAfterRestrictionIso f V).hom.app (DerivedCategory.Plus.Q.obj K) =
    (B f V).rightDerivedFunctorPlusUnit.app ((A f V).mapCochainComplexPlus.obj K) ≫
      (B f V).rightDerivedFunctorPlus.map ((A f V).rightDerivedFunctorPlusUnit.app K) := by
  have h := Functor.rightDerivedNatTrans_app (A f V ⋙ B f V).rightDerivedFunctorPlus
    ((A f V).rightDerivedFunctorPlus ⋙ (B f V).rightDerivedFunctorPlus)
    (A f V ⋙ B f V).rightDerivedFunctorPlusUnit (compositionAfterRestrictionUnit f V)
    (CochainComplex.Plus.quasiIso _) (𝟙 _) K
  change _ ≫ (derivedCompositionAfterRestrictionIso f V).hom.app (DerivedCategory.Plus.Q.obj K) =
    𝟙 _ ≫ (compositionAfterRestrictionUnit f V).app K at h
  simp only [compositionAfterRestrictionUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at h
  rw [(DerivedCategory.Plus.Q (C := RationalSheaves (opTop V))).map_id] at h
  exact h.trans (Category.id_comp _)

/-- The natural open base-change isomorphism for rational bounded-below
derived sheaves. A restricted injective complex is flasque, so the
comparison is defined with the native right-derived units on both sides. -/
def derivedOpenBaseChangeIso :
    derivedRationalPushforward f ⋙ (openRestriction V).rightDerivedFunctorPlus ≅
      (openRestriction (sourceOpen f V)).rightDerivedFunctorPlus ⋙ derivedRationalPushforward (restrictedMap f V) :=
  (rightDerivedCompositionIsoOfExact (rationalSheafPushforward f) (openRestriction V)).symm ≪≫
    rightDerivedNatIso (ordinaryOpenBaseChangeIso f V) ≪≫ derivedCompositionAfterRestrictionIso f V

/-- The base-change arrow preserves the termwise open comparison through
the two native derived units. -/
theorem derivedOpenBaseChangeIso_unit (K : CochainComplex.Plus (RationalSheaves X)) :
    let F := rationalSheafPushforward f
    let G := openRestriction V
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (derivedOpenBaseChangeIso f V).hom.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompNatIso F G (ordinaryOpenBaseChangeIso f V)).hom.app K) ≫
      (B f V).rightDerivedFunctorPlusUnit.app ((A f V).mapCochainComplexPlus.obj K) ≫
      (B f V).rightDerivedFunctorPlus.map ((A f V).rightDerivedFunctorPlusUnit.app K) := by
  let F := rationalSheafPushforward f
  let G := openRestriction V
  let e := ((rightDerivedCompositionIsoOfExact F G).symm ≪≫ rightDerivedNatIso (ordinaryOpenBaseChangeIso f V))
  let d := derivedCompositionAfterRestrictionIso f V
  let P := (DerivedCategory.Plus.Q (C := RationalSheaves X)).obj K
  let u := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let v := G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  let w := DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompNatIso F G (ordinaryOpenBaseChangeIso f V)).hom.app K)
  let c := (A f V ⋙ B f V).rightDerivedFunctorPlusUnit.app K
  have he : (derivedOpenBaseChangeIso f V).hom.app P = e.hom.app P ≫ d.hom.app P := by
    simp only [derivedOpenBaseChangeIso, e, d, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rfl
  have h : u ≫ v ≫ e.hom.app P = w ≫ c := rightDerivedCompNatIso_normalized F G (ordinaryOpenBaseChangeIso f V)
    (fun _ => isIso_rightDerivedUnit_of_exact G _) K
  change u ≫ v ≫ (derivedOpenBaseChangeIso f V).hom.app P = _
  calc
    _ = (u ≫ v ≫ e.hom.app P) ≫ d.hom.app P := by rw [he]; simp only [Category.assoc]
    _ = (w ≫ c) ≫ d.hom.app P := congrArg (· ≫ _) h
    _ = _ := by rw [Category.assoc, derivedCompositionAfterRestrictionIso_unit]

/-- On the derived direct image of the constants, the open comparison
recovers the constants on the actual inverse image of the chosen open. -/
def directImageConstantOpenBaseChangeIso :
    (openRestriction V).rightDerivedFunctorPlus.obj (directImageConstant f) ≅
      directImageConstant (restrictedMap f V) :=
  (derivedOpenBaseChangeIso f V).app (constantRationalComplex X) ≪≫
    (derivedRationalPushforward (restrictedMap f V)).mapIso
      (rightDerivedSingleTransport (openRestriction (sourceOpen f V)) (openRestrictionConstantIso (sourceOpen f V)) 0)

private abbrev t (Y : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)
private abbrev H (Y : TopCat.{0}) (n : ℤ) := rationalHypercohomology Y n

private abbrev compactImage := directImageConstant f
private abbrev openImage := directImageConstant (restrictedMap f V)
private abbrev openLayer :=
  (DerivedCategory.Plus.singleFunctor (RationalSheaves (opTop V)) 4).obj
    (directImageSheafFour (restrictedMap f V))

/-- The native degree-four layer of the lower Leray truncation. -/
def openLerayLayerFour : ((t (opTop V)).truncLE 4).obj (openImage f V) ⟶ openLayer f V :=
  ((t (opTop V)).truncGEπ 4).app (((t (opTop V)).truncLE 4).obj (openImage f V)) ≫
    (Mumford.LeraySingleLayer.sliceSingleIso 4).hom.app (openImage f V)

/-- The restriction arrow obtained directly on the native derived
direct image of the compact family by open base change. -/
def compactToOpenLerayRestriction (n : ℤ) :
    (H S n).obj (compactImage f) ⟶ (H (opTop V) n).obj (openImage f V) :=
  derivedRestriction V.inclusion' (openRestriction V) (openRestrictionAdjunction V) n
    (directImageConstantOpenBaseChangeIso f V).hom

/-- A class on the compact family with vanishing open Leray edge comes
from the parabolic degree-four layer if the compact lower truncation
has a retraction. Both direct images and the base change here are native. -/
theorem compactKernel_mem_parabolicFour
    (r : compactImage f ⟶ ((t S).truncLE 4).obj (compactImage f))
    (hr : ((t S).truncLEι 4).app (compactImage f) ≫ r = 𝟙 _)
    (x : (H S 5).obj (compactImage f))
    (hx : lerayEdge (restrictedMap f V) 5
      ((hypercohomology_pushforwardIso (restrictedMap f V) 5 (constantRationalComplex (opTop (sourceOpen f V)))).hom
        (compactToOpenLerayRestriction f V 5 x)) = 0) :
    ∃ y : (H (opTop V) 5).obj (((t (opTop V)).truncLE 4).obj (openImage f V)),
      compactToOpenLerayRestriction f V 5 x =
        (H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (openImage f V)) y ∧
      (H (opTop V) 5).map (openLerayLayerFour f V) y ∈
        (parabolicLayerInclusion V.inclusion' 4 5 (openLayer f V)).hom.range := by
  let g := restrictedMap f V
  let c := hypercohomology_pushforwardIso g 5 (constantRationalComplex (opTop (sourceOpen f V)))
  let Y := compactToOpenLerayRestriction f V 5 x
  have hL : c.hom Y ∈ (lerayStepOne g 5).hom.range := by
    rw [lerayStepOne_range_eq_ker_edge]
    exact hx
  obtain ⟨y, hy⟩ := hL
  have hI : Function.Injective c.hom := (ConcreteCategory.bijective_of_isIso c.hom).injective
  have hy' : Y = (H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (openImage f V)) y :=
    hI hy.symm
  exact ⟨y, hy', compactLerayClass_mem_parabolicLayer V.inclusion' (openRestriction V)
    (openRestrictionAdjunction V) 4 5 (directImageConstantOpenBaseChangeIso f V) r hr
    (openLerayLayerFour f V) x y hy'⟩

/-- The native open Leray class admits a parabolic lift once the compact degree-five edge vanishes.
In the paper's affine parameter open, after removing the smooth-fiber restriction,
the residual test is vanishing of the edge germs at the finitely many deleted parameters. -/
theorem compactKernel_mem_parabolicFour_of_zeroCompactEdge
    (x : (H S 5).obj (compactImage f))
    (hx : lerayEdge f 5
      ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom x) = 0) :
    ∃ y : (H (opTop V) 5).obj (((t (opTop V)).truncLE 4).obj (openImage f V)),
      compactToOpenLerayRestriction f V 5 x =
        (H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (openImage f V)) y ∧
      (H (opTop V) 5).map (openLerayLayerFour f V) y ∈
        (parabolicLayerInclusion V.inclusion' 4 5 (openLayer f V)).hom.range :=
  compactLerayClass_exists_parabolicLayer_of_zeroCompactEdge V.inclusion' (openRestriction V)
    (openRestrictionAdjunction V) f (restrictedMap f V) (directImageConstantOpenBaseChangeIso f V)
    (openLerayLayerFour f V) x hx


#print axioms ordinaryOpenBaseChangeIso
#print axioms derivedOpenBaseChangeIso
#print axioms directImageConstantOpenBaseChangeIso
#print axioms compactKernel_mem_parabolicFour
#print axioms compactKernel_mem_parabolicFour_of_zeroCompactEdge

end

end MumfordUpstream.RationalDirectImageOpenBaseChange
