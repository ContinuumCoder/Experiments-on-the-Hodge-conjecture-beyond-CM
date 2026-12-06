import MumfordUpstream.CubicDeligneShiftedOrientation
import MumfordUpstream.CubicSupportOrientationCohomology
import MumfordUpstream.CubicSupportNormalizedLift
import MumfordUpstream.CubicOrientedDeligneComparison
import MumfordUpstream.OpenDeckRestriction
import MumfordUpstream.CubicRegularSigns
import MumfordUpstream.RationalCoefficientFullFaithfulness
import MumfordUpstream.LocalOrientationDeckDetection

/-! # The actual cubic Deligne image and the support model have the same oriented deck action -/

namespace MumfordUpstream.CubicNormalizedIntrinsicDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicRegularSigns
open MumfordUpstream.CubicNormalSupportSheaf MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicRegularAugmentationQuotient MumfordUpstream.CubicInjectiveOrientationDeck
open MumfordUpstream.CubicSingularOrientationDeck MumfordUpstream.CubicSupportOrientationCohomology
open MumfordUpstream.CubicDeligneAdditiveOrientation MumfordUpstream.CubicIntrinsicShiftedImageDeck
open MumfordUpstream.CubicDeligneShiftedOrientation MumfordUpstream.CubicOrientedDeligneComparison
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSupportNormalizedLift
open MumfordUpstream.CubicSupportRegularDeckLift MumfordUpstream.CubicGeometricSupportTruncation
open MumfordUpstream.RationalCoefficientFullFaithfulness MumfordUpstream.LocalOrientationDeckDetection
open MumfordUpstream.RationalAdditiveDeck MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.SupportCoefficientNormalization
open MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.OpenDeckRestriction MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.CubicSupportRegularUniqueness
open MumfordUpstream.CubicSupportExcision
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalLocalPurity.Cycles
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (T : TopCat.{0}) := T.Sheaf Ab
private abbrev X : TopCat.{0} := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W : TopCat.{0} := ambientRegularTop
private abbrev Z : TopCat.{0} := compactWitnessTop
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev EW : W ≅ W := TopCat.isoOfHomeo ambientRegularSignHomeomorphism
local instance qDerived (T : TopCat.{0}) : HasDerivedCategory (RationalSheaves T) := HasDerivedCategory.standard _
local instance aDerived (T : TopCat.{0}) : HasDerivedCategory (AS T) := HasDerivedCategory.standard _
local instance ambientRationalDerived : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance regularRationalDerived : HasDerivedCategory (RationalSheaves W) := HasDerivedCategory.standard _
local instance closedRationalDerived : HasDerivedCategory (RationalSheaves Z) := HasDerivedCategory.standard _
local instance ambientAdditiveDerived : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance regularAdditiveDerived : HasDerivedCategory (AS W) := HasDerivedCategory.standard _
local instance qSheafify (T : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology T) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance qPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _

private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev Q := TopCat.Sheaf.pushforward Ab EW.hom
private abbrev R := U.isOpenEmbedding.sheafPullback Ab
private abbrev J := TopCat.Sheaf.pullback C U.inclusion'
private abbrev V := rationalSheafForget X
private abbrev VW := rationalSheafForget W
local instance pAdd : P.Additive where map_add := by intros; rfl
local instance rAdd : R.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U
local instance vAdd : V.Additive := rationalSheafForgetAdditive X
local instance vwAdd : VW.Additive := rationalSheafForgetAdditive W
local instance rLimits : PreservesFiniteLimits R := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X U
local instance rColimits : PreservesFiniteColimits R := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X U
local instance pEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor
private abbrev f : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
local instance closedAdditive : (rationalSheafPushforward f).Additive where map_add := by intros; rfl

private abbrev t := DerivedCategory.Plus.TStructure.t (C := AS X)
private abbrev S := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev D := compactShiftedAdditiveImage
private abbrev HR := R.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (AS W) 2
private abbrev H := DerivedCategory.Plus.homologyFunctor (AS X) 2
private abbrev N := ambientDivisorCohomologySheaf 2
private abbrev L := (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0).obj compactClosedDeligneImage
private abbrev A := constantRationalSheaf X
private abbrev a := compactCubicOrientationMap
private abbrev b := compactDeligneImageAugmentationH0
private abbrev p := compactSupportOrientation
private abbrev v := rationalSheafForgetConstantIso X
private abbrev q := v.hom ≫ compactShiftedDeligneOrientation

private def coeffOpenIso : V ⋙ R ≅ J ⋙ VW :=
  (Iso.refl (V ⋙ R)) ≪≫ Functor.isoWhiskerRight (U.isOpenEmbedding.sheafPullbackIso C).symm VW

private abbrev cS : H.obj S ≅ V.obj N := compactSupportH2Iso ≪≫ (compactRelativeToSupportedInjectiveCohomologySheafIso 2).symm
private abbrev cD : H.obj D ≅ V.obj L := compactShiftedDeligneH2Iso
private abbrev τ := v ≪≫ compactShiftedDeligneConstantScalarIso
private def constantSourceIso : A ≅ A := (rationalSheafForget_fullyFaithful X).preimageIso τ

private theorem constantSourceIso_normalized : V.map constantSourceIso.hom = τ.hom :=
  (rationalSheafForget_fullyFaithful X).map_preimage τ.hom

private theorem cS_normalized : p ≫ cS.hom = V.map a := by
  let h := compactSupportH2Iso
  let v₀ := compactRelativeToSupportedInjectiveCohomologySheafIso 2
  have hz : compactSupportedInjectiveOrientation = V.map a ≫ v₀.hom := Category.assoc _ _ _
  change (compactSupportedInjectiveOrientation ≫ h.inv) ≫ (h.hom ≫ v₀.inv) = _
  rw [hz]
  simp only [Category.assoc, h.inv_hom_id_assoc, v₀.hom_inv_id, Category.comp_id]

private theorem cD_normalized : q ≫ cD.hom = V.map (constantSourceIso.hom ≫ b) := by
  change (v.hom ≫ compactShiftedDeligneOrientation) ≫ cD.hom = _
  rw [Category.assoc, compactShiftedDeligneOrientation_compare, V.map_comp, constantSourceIso_normalized]
  exact (Category.assoc _ _ _).symm

private theorem newRegularQuotient (x : W) :
    (IsIso ((rationalStalkFunctor x).map (J.map a)) ∧ IsIso ((rationalStalkFunctor x).map (J.map (constantSourceIso.hom ≫ b)))) ∨
      (IsZero ((rationalStalkFunctor x).obj (J.obj N)) ∧ IsZero ((rationalStalkFunctor x).obj (J.obj L))) := by
  rcases regular_quotients x with h | h
  · let O := J ⋙ rationalStalkFunctor x
    let : IsIso (O.map b) := h.2
    refine .inl ⟨h.1, ?_⟩
    change IsIso (O.map (constantSourceIso.hom ≫ b))
    rw [O.map_comp]
    infer_instance
  · exact .inr h

private def quotientComparison : J.obj N ≅ J.obj L :=
  moduleSheafLocalQuotientIso (J.map a) (J.map (constantSourceIso.hom ≫ b)) newRegularQuotient

private theorem quotientComparison_comm : J.map a ≫ quotientComparison.hom = J.map (constantSourceIso.hom ≫ b) :=
  moduleSheafLocalQuotientIso_comm _ _ _

private def orientedRegularComparison : HR.obj S ≅ HR.obj D :=
  let h := derivedExactCohomologyNatIso R 2
  let e := h.app S ≪≫ R.mapIso cS ≪≫ coeffOpenIso.app N
  let d := h.app D ≪≫ R.mapIso cD ≪≫ coeffOpenIso.app L
  e ≪≫ VW.mapIso quotientComparison ≪≫ d.symm

/-- The oriented support comparison in the same shift convention as the
intrinsic relative realization. -/
def compactShiftedOrientedSupportIso : S ≅ D := by
  let J₀ := derivedRationalPushforward f
  let G := V.rightDerivedFunctorPlus
  exact compactCubicOrientedAdditiveDeligneIso ≪≫ G.mapIso ((J₀.commShiftIso (-2 : ℤ)).app compactWitnessDeligneComplex) ≪≫
    ((G.commShiftIso (-2 : ℤ)).app compactClosedDeligneImage)

/-- The specified oriented comparison with the shifted closed intrinsic Deligne image. -/
def compactNormalizedIntrinsicSupportIso : S ≅ D :=
  compactSupportComparisonNormalized compactShiftedOrientedSupportIso orientedRegularComparison

private theorem regularOrientation_square :
    R.map p ≫ R.map (H.map compactNormalizedIntrinsicSupportIso.hom) = R.map q := by
  let F := R
  let G := VW
  let η := coeffOpenIso.hom
  let h := (derivedExactCohomologyNatIso R 2).hom
  let e := compactNormalizedIntrinsicSupportIso.hom
  let d := quotientComparison.hom
  have h₀ : HR.map e = orientedRegularComparison.hom :=
    compactSupportComparisonNormalized_homology compactShiftedOrientedSupportIso orientedRegularComparison
  have h₁ : F.map (H.map e) ≫ F.map cD.hom ≫ η.app L = F.map cS.hom ≫ η.app N ≫ G.map d := by
    apply (cancel_epi (h.app S)).mp
    have he : HR.map e ≫ h.app D = h.app S ≫ F.map (H.map e) := h.naturality e
    rw [← Category.assoc (h.app S), ← he, Category.assoc, h₀]
    let c₀ := (derivedExactCohomologyNatIso R 2).app D
    let c₁ := F.mapIso cD
    let c₂ := coeffOpenIso.app L
    change ((h.app S ≫ F.map cS.hom ≫ η.app N) ≫ G.map d ≫ c₂.inv ≫ c₁.inv ≫ c₀.inv) ≫
      c₀.hom ≫ c₁.hom ≫ c₂.hom = _
    simp only [Category.assoc, c₀.inv_hom_id_assoc, c₁.inv_hom_id_assoc, c₂.inv_hom_id]
    exact congrArg (fun m => h.app S ≫ F.map cS.hom ≫ η.app N ≫ m) (Category.comp_id (G.map d))
  let c := (R.mapIso cD ≪≫ coeffOpenIso.app L)
  apply (cancel_mono c.hom).mp
  have hP : F.map p ≫ F.map cS.hom = F.map (V.map a) := by rw [← F.map_comp, cS_normalized]
  have hQ : F.map q ≫ F.map cD.hom = F.map (V.map (constantSourceIso.hom ≫ b)) := by rw [← F.map_comp, cD_normalized]
  have hA : F.map (V.map a) ≫ η.app N = η.app A ≫ G.map (J.map a) := η.naturality a
  have hB : F.map (V.map (constantSourceIso.hom ≫ b)) ≫ η.app L = η.app A ≫ G.map (J.map (constantSourceIso.hom ≫ b)) :=
    η.naturality (constantSourceIso.hom ≫ b)
  change (F.map p ≫ F.map (H.map e)) ≫ F.map cD.hom ≫ η.app L = F.map q ≫ F.map cD.hom ≫ η.app L
  calc
    _ = F.map p ≫ (F.map (H.map e) ≫ F.map cD.hom ≫ η.app L) := by simp only [Category.assoc]
    _ = (F.map p ≫ F.map cS.hom) ≫ η.app N ≫ G.map d := by rw [h₁]; simp only [Category.assoc]
    _ = η.app A ≫ G.map (J.map a ≫ d) := by rw [hP, ← Category.assoc, hA, G.map_comp, Category.assoc]
    _ = _ := by rw [quotientComparison_comm, ← hB, ← Category.assoc, hQ]

private theorem regularOrientation_epi : Epi (R.map p) := by
  let η := coeffOpenIso
  let d := R.mapIso cS ≪≫ η.app N
  let Q₀ := VW
  let : Epi (J.map a) := compactRegularNormalOrientation_epi
  let : Q₀.PreservesEpimorphisms := inferInstanceAs ((rationalSheafForget W).PreservesEpimorphisms)
  have h : R.map p ≫ d.hom = η.hom.app A ≫ Q₀.map (J.map a) := by
    change R.map p ≫ R.map cS.hom ≫ η.hom.app N = _
    rw [← Category.assoc, ← R.map_comp, cS_normalized]
    exact η.hom.naturality a
  let : Epi (R.map p ≫ d.hom) := h ▸ inferInstance
  have he : (R.map p ≫ d.hom) ≫ d.inv = R.map p := by
    rw [Category.assoc, d.hom_inv_id]
    exact Category.comp_id _
  exact he ▸ (show Epi ((R.map p ≫ d.hom) ≫ d.inv) from inferInstance)

private theorem shiftedOrientation_sign :
    q ≫ H.map compactShiftedAdditiveImageDeck ≫ (derivedExactCohomologyNatIso P 2).hom.app D =
      V.map (constantSheafRestriction E.hom) ≫ P.map q := by
  let c := constantRestriction E.hom (AddCommGrpCat.of ℚ)
  have h : v.hom ≫ c = V.map (constantSheafRestriction E.hom) ≫ P.map v.hom := by
    have he := rationalConstantRestriction_forget E.hom
    change V.map (constantSheafRestriction E.hom) ≫ 𝟙 _ ≫ P.map v.hom = v.hom ≫ c at he
    rw [Category.id_comp] at he
    exact he.symm
  rw [Category.assoc, compactShiftedDeligneOrientation_deck, ← Category.assoc, h, P.map_comp, Category.assoc]

/-- The positive normal orientation makes the actual supported and intrinsic
closed Deligne deck maps agree already in the ambient derived category. -/
theorem compactNormalizedIntrinsicSupportIso_deck :
    compactNormalizedIntrinsicSupportIso.hom ≫ compactShiftedAdditiveImageDeck =
      (compactGeometricSupportTruncationDeck 5).hom ≫ P.rightDerivedFunctorPlus.map compactNormalizedIntrinsicSupportIso.hom := by
  let d := compactShiftedAdditiveImageDeck
  let : IsIso d := compactShiftedAdditiveImageDeck_isIso
  let e := @asIso _ _ _ _ d inferInstance
  let : Epi (R.map p) := regularOrientation_epi
  let η := openDeckRestrictionIso U E EW ambientRegularInclusion_equivariant Ab
  have h := restrictedDerivedDeckSquare_of_orientation P R Q η 2 compactNormalizedIntrinsicSupportIso.hom
    (compactGeometricSupportTruncationDeck 5).hom d (V.map (constantSheafRestriction E.hom)) p q
    compactSupportOrientation_deck shiftedOrientation_sign regularOrientation_square
  exact geometricSupportDeck_of_regular compactNormalizedIntrinsicSupportIso e h

/-- A morphism into the literal ambient supported complex that has the
positive ordinary normal orientation on the smooth divisor is the
normalized intersection-cohomology support morphism. -/
theorem compactIntrinsicSupport_hom_eq_of_regular_orientation
    (f : D ⟶ compactCubicAdditiveSupportModel)
    (hf : R.map q ≫ R.map (H.map f) =
      R.map p ≫ R.map (H.map ((t.truncLEι 5).app compactCubicAdditiveSupportModel))) :
    f = compactNormalizedIntrinsicSupportIso.inv ≫
      (t.truncLEι 5).app compactCubicAdditiveSupportModel := by
  let T := compactCubicAdditiveSupportModel
  let e := compactNormalizedIntrinsicSupportIso
  let i : S ⟶ T := (t.truncLEι 5).app T
  let η : HR ≅ H ⋙ R := derivedExactCohomologyNatIso R 2
  let : Epi (R.map p) := regularOrientation_epi
  let : Epi (R.map q) := regularOrientation_square ▸
    (show Epi (R.map p ≫ R.map (H.map e.hom)) from inferInstance)
  have hn : R.map q ≫ R.map (H.map (e.inv ≫ i)) = R.map p ≫ R.map (H.map i) := by
    rw [← regularOrientation_square, Category.assoc, ← R.map_comp, ← H.map_comp,
      e.hom_inv_id_assoc]
  have h : R.map (H.map f) = R.map (H.map (e.inv ≫ i)) :=
    (cancel_epi (R.map q)).1 (hf.trans hn.symm)
  apply compactCubicSupport_hom_ext_of_regularH2 e
  change HR.map f = HR.map (e.inv ≫ i)
  let u := (η.app T).hom
  let : IsIso u := (η.app T).isIso_hom
  let : Mono u := inferInstance
  apply (cancel_mono u).1
  exact (η.hom.naturality f).trans ((congrArg ((η.app D).hom ≫ ·) h).trans
    (η.hom.naturality (e.inv ≫ i)).symm)

private abbrev additiveStalk (x : W) :=
  sheafToPresheaf (Opens.grothendieckTopology W) Ab ⋙ TopCat.Presheaf.stalkFunctor Ab x

private theorem regularTargetStalk_zero_off (x : W) (hx : x ∉ Set.range regularCubicInclusion) :
    IsZero ((additiveStalk x).obj (R.obj (H.obj compactCubicAdditiveSupportModel))) := by
  let T := compactCubicAdditiveSupportModel
  let i : S ⟶ T := (t.truncLEι 5).app T
  let : IsIso (H.map i) := truncLEι_cohomology_isIso T 5 2 (by decide)
  let e := (R.mapIso (asIso (H.map i))).symm ≪≫ R.mapIso cS ≪≫ coeffOpenIso.app N
  let s := (additiveStalk x).mapIso e ≪≫ (rationalStalkForgetIso x (J.obj N)).symm
  have hx' : U.inclusion' x ∉ Set.range witnessInclusion := by
    rw [regularCubicInclusion_range] at hx
    exact hx
  have h := compactCubicRelativeStalk_isZero_off 2 (U.inclusion' x) hx'
  have hR := ((stalkRationalPullbackIso U.inclusion' x).app N).isZero_iff.mp h
  exact s.isZero_iff.mpr ((forget₂ (ModuleCat.{0} ℚ) Ab).map_isZero hR)

/-- The Betti realization of a support morphism sends the constant
generator to the positive normal class at each regular divisor point. -/
def compactIntrinsicSupportHasPositiveNormalOrientation (f : D ⟶ compactCubicAdditiveSupportModel) : Prop :=
  ∀ x : W, x ∈ Set.range regularCubicInclusion →
      (additiveStalk x).map (R.map q ≫ R.map (H.map f)) =
        (additiveStalk x).map
          (R.map p ≫ R.map (H.map ((t.truncLEι 5).app compactCubicAdditiveSupportModel)))

private abbrev UQ : C ⥤ Ab := forget₂ _ _

@[reassoc]
private theorem rationalStalkForgetIso_inv_naturality (x : W) {F G : RationalSheaves W}
    (u : F ⟶ G) :
    (additiveStalk x).map (VW.map u) ≫ (rationalStalkForgetIso x G).inv =
      (rationalStalkForgetIso x F).inv ≫ UQ.map ((rationalStalkFunctor x).map u) := by
  let P := (VW.obj F).presheaf
  let P' := (VW.obj G).presheaf
  let SF := TopCat.Presheaf.stalkFunctor C x
  apply P.stalk_hom_ext
  intro B hx
  have hF : P.germ B x hx ≫ (rationalStalkForgetIso x F).inv = UQ.map (F.presheaf.germ B x hx) :=
    ι_preservesColimitIso_inv UQ ((OpenNhds.inclusion x).op ⋙ F.presheaf) (Opposite.op ⟨B, hx⟩)
  have hG : P'.germ B x hx ≫ (rationalStalkForgetIso x G).inv = UQ.map (G.presheaf.germ B x hx) :=
    ι_preservesColimitIso_inv UQ ((OpenNhds.inclusion x).op ⋙ G.presheaf) (Opposite.op ⟨B, hx⟩)
  have h := TopCat.Presheaf.stalkFunctor_map_germ B x hx u.hom
  have h' :
      P.germ B x hx ≫ (additiveStalk x).map (VW.map u) =
        UQ.map (u.hom.app (Opposite.op B)) ≫ P'.germ B x hx :=
    TopCat.Presheaf.stalkFunctor_map_germ B x hx (VW.map u).hom
  calc
    _ = (P.germ B x hx ≫ (additiveStalk x).map (VW.map u)) ≫
        (rationalStalkForgetIso x G).inv := (Category.assoc _ _ _).symm
    _ = UQ.map (u.hom.app (Opposite.op B) ≫ G.presheaf.germ B x hx) := by
      rw [h', Category.assoc, hG, UQ.map_comp]
    _ = (P.germ B x hx ≫ (rationalStalkForgetIso x F).inv) ≫ UQ.map (SF.map u.hom) := by
      rw [← h, UQ.map_comp, hF]
    _ = _ := Category.assoc _ _ _

private def constantRestrictedStalkIso (x : W) :
    UQ.obj (ModuleCat.of ℚ ℚ) ≅ (additiveStalk x).obj (R.obj (V.obj A)) :=
  UQ.mapIso (constantStalkIso (U.inclusion' x)) ≪≫
    UQ.mapIso ((stalkRationalPullbackIso U.inclusion' x).app A) ≪≫
    rationalStalkForgetIso x (J.obj A) ≪≫ (additiveStalk x).mapIso (coeffOpenIso.app A).symm

private def supportTargetStalkIso (x : W) :
    (additiveStalk x).obj (R.obj (H.obj compactCubicAdditiveSupportModel)) ≅
      UQ.obj ((rationalStalkFunctor x).obj (J.obj N)) := by
  let T := compactCubicAdditiveSupportModel
  let i : S ⟶ T := (t.truncLEι 5).app T
  let : IsIso (H.map i) := truncLEι_cohomology_isIso T 5 2 (by decide)
  let e := (R.mapIso (asIso (H.map i))).symm ≪≫ R.mapIso cS ≪≫ coeffOpenIso.app N
  exact (additiveStalk x).mapIso e ≪≫ (rationalStalkForgetIso x (J.obj N)).symm

/-- The degree-two value of the support morphism on the canonical unit
of the source constant sheaf at a regular point. -/
def compactIntrinsicSupportValueAtUnit
    (f : D ⟶ compactCubicAdditiveSupportModel) (x : W) :
    (additiveStalk x).obj (R.obj (H.obj compactCubicAdditiveSupportModel)) :=
  ((additiveStalk x).map (R.map q ≫ R.map (H.map f))) ((constantRestrictedStalkIso x).hom (1 : ℚ))

/-- The complex normal orientation, expressed on the same degree-two
stalk as the actual support realization. -/
def compactIntrinsicPositiveNormalValue (x : W) :
    (additiveStalk x).obj (R.obj (H.obj compactCubicAdditiveSupportModel)) :=
  ((additiveStalk x).map
    (R.map p ≫ R.map (H.map ((t.truncLEι 5).app compactCubicAdditiveSupportModel))))
    ((constantRestrictedStalkIso x).hom (1 : ℚ))

/-- View the derived support stalk in ordinary rational relative cohomology
at the corresponding point of the ambient projective space. -/
def compactIntrinsicSupportStalkIso (x : W) :
    (additiveStalk x).obj (R.obj (H.obj compactCubicAdditiveSupportModel)) ≅
      UQ.obj ((rationalStalkFunctor (U.inclusion' x)).obj N) :=
  supportTargetStalkIso x ≪≫ UQ.mapIso ((stalkRationalPullbackIso U.inclusion' x).app N).symm

set_option maxHeartbeats 3900000 in
/-- The positive degree-two value in the derived support model is the
germ of the ordinary rational complex normal orientation section. -/
theorem compactIntrinsicPositiveNormalValue_eq_germ (x : W) :
    (compactIntrinsicSupportStalkIso x).hom (compactIntrinsicPositiveNormalValue x) =
      N.presheaf.germ ⊤ (U.inclusion' x) (by trivial) compactCubicDivisorOrientation := by
  let F := additiveStalk x
  let η := coeffOpenIso
  let T := compactCubicAdditiveSupportModel
  let i : S ⟶ T := (t.truncLEι 5).app T
  let : IsIso (H.map i) := truncLEι_cohomology_isIso T 5 2 (by decide)
  let e := (stalkRationalPullbackIso U.inclusion' x)
  let d := (R.mapIso (asIso (H.map i))).symm ≪≫ R.mapIso cS ≪≫ η.app N
  let b := R.map p ≫ R.map (H.map i)
  let a₀ := (constantStalkIso (U.inclusion' x)).hom
  let gA := rationalStalkForgetIso x (J.obj A)
  let gN := rationalStalkForgetIso x (J.obj N)
  have hCancel : R.map (H.map i) ≫ R.map (asIso (H.map i)).inv = 𝟙 (R.obj (H.obj S)) := by
    have hi : H.map i ≫ (asIso (H.map i)).inv = 𝟙 (H.obj S) :=
      (asIso (H.map i)).hom_inv_id
    rw [← R.map_comp, hi, R.map_id]
  have hd : b ≫ d.hom = η.hom.app A ≫ VW.map (J.map a) := by
    calc
      _ = R.map p ≫ R.map cS.hom ≫ η.hom.app N := by
        change (R.map p ≫ R.map (H.map i)) ≫
          R.map (asIso (H.map i)).inv ≫ R.map cS.hom ≫ η.hom.app N = _
        rw [Category.assoc, ← Category.assoc (R.map (H.map i)), hCancel, Category.id_comp]
      _ = _ := by
        rw [← Category.assoc, ← R.map_comp, cS_normalized]
        exact η.hom.naturality a
  have hF :
      F.map (η.inv.app A) ≫ F.map b ≫ F.map d.hom =
      F.map (VW.map (J.map a)) := by
    rw [← F.map_comp, ← F.map_comp, hd, Iso.inv_hom_id_app_assoc]
  have he :
      UQ.map (e.hom.app A) ≫ UQ.map ((rationalStalkFunctor x).map (J.map a)) ≫
        UQ.map (e.inv.app N) =
      UQ.map ((rationalStalkFunctor (U.inclusion' x)).map a) := by
    have hn : (rationalStalkFunctor (U.inclusion' x)).map a ≫ e.hom.app N =
        e.hom.app A ≫ (rationalStalkFunctor x).map (J.map a) := e.hom.naturality a
    rw [← UQ.map_comp, ← UQ.map_comp, ← Category.assoc, ← hn,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hEval :
      (constantRestrictedStalkIso x).hom ≫ F.map b ≫ (compactIntrinsicSupportStalkIso x).hom =
        UQ.map (a₀ ≫ (rationalStalkFunctor (U.inclusion' x)).map a) := by
    change (UQ.map a₀ ≫ UQ.map (e.hom.app A) ≫ gA.hom ≫ F.map (η.inv.app A)) ≫ F.map b ≫
        (F.map d.hom ≫ gN.inv ≫ UQ.map (e.inv.app N)) = _
    calc
      _ = UQ.map a₀ ≫ UQ.map (e.hom.app A) ≫ gA.hom ≫
          (F.map (η.inv.app A) ≫ F.map b ≫ F.map d.hom) ≫ gN.inv ≫ UQ.map (e.inv.app N) := by
        simp only [Category.assoc]
      _ = UQ.map a₀ ≫ UQ.map (e.hom.app A) ≫ gA.hom ≫
          gA.inv ≫ UQ.map ((rationalStalkFunctor x).map (J.map a)) ≫ UQ.map (e.inv.app N) := by
        rw [hF]
        exact congrArg (fun u => UQ.map a₀ ≫ UQ.map (e.hom.app A) ≫ gA.hom ≫ u)
          (rationalStalkForgetIso_inv_naturality_assoc x (J.map a) (UQ.map (e.inv.app N)))
      _ = _ := by rw [gA.hom_inv_id_assoc, he, UQ.map_comp]
  have hv := ConcreteCategory.congr_hom hEval (1 : ℚ)
  change (compactIntrinsicSupportStalkIso x).hom (compactIntrinsicPositiveNormalValue x) =
    (rationalStalkFunctor (U.inclusion' x)).map a (a₀ 1) at hv
  exact hv.trans (sectionConstantMap_stalk_one N compactCubicDivisorOrientation (U.inclusion' x))

/-- At a regular divisor point this value is the ordinary positive
normal-line Thom class under the actual transverse-coordinate comparison. -/
theorem compactIntrinsicPositiveNormalValue_eq_local_thom (x : cubicRegularTop) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (T : ImmersionNormalPair E ℂ witnessInclusion x.val),
      (ambientDivisorCohomologySheafStalkIso 2 (witnessInclusion x.val)).hom
        ((compactIntrinsicSupportStalkIso (regularCubicInclusion x)).hom
          (compactIntrinsicPositiveNormalValue (regularCubicInclusion x))) =
        (T.normalStalkCohomologyIso 2).hom normalLineOrientation := by
  obtain ⟨E, hE, hE', T, hT⟩ := compactCubicDivisorOrientation_germ_eq_positiveNormal x.val x.property
  refine ⟨E, hE, hE', T, ?_⟩
  rw [compactIntrinsicPositiveNormalValue_eq_germ]
  exact hT

/-- The normalization of a realized support morphism is determined by its value
on one at each actual regular divisor point. -/
theorem compactIntrinsicSupport_hasPositiveNormalOrientation_iff_value
    (f : D ⟶ compactCubicAdditiveSupportModel) :
    compactIntrinsicSupportHasPositiveNormalOrientation f ↔
      ∀ x : W, x ∈ Set.range regularCubicInclusion →
        compactIntrinsicSupportValueAtUnit f x = compactIntrinsicPositiveNormalValue x := by
  constructor
  · intro h x hx
    exact ConcreteCategory.congr_hom (h x hx) ((constantRestrictedStalkIso x).hom (1 : ℚ))
  · intro h x hx
    let e := constantRestrictedStalkIso x
    let d := supportTargetStalkIso x
    let a := (additiveStalk x).map (R.map q ≫ R.map (H.map f))
    let b := (additiveStalk x).map
      (R.map p ≫ R.map (H.map ((t.truncLEι 5).app compactCubicAdditiveSupportModel)))
    let a₁ := AddMonoidHom.toRatLinearMap (show ℚ →+ (rationalStalkFunctor x).obj (J.obj N)
      from (e.hom ≫ a ≫ d.hom).hom)
    let b₁ := AddMonoidHom.toRatLinearMap (show ℚ →+ (rationalStalkFunctor x).obj (J.obj N)
      from (e.hom ≫ b ≫ d.hom).hom)
    have hunit : a₁ 1 = b₁ 1 := congrArg d.hom (h x hx)
    have hline : a₁ = b₁ := LinearMap.ext_ring hunit
    have hcomp : e.hom ≫ a ≫ d.hom = e.hom ≫ b ≫ d.hom := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro r
      exact DFunLike.congr_fun hline r
    exact (cancel_epi e.hom).mp ((cancel_mono d.hom).mp (by
      simpa only [Category.assoc] using hcomp))

/-- A comparison can be normalized in the ordinary rational relative
stalks by checking the germ of the positive complex orientation. -/
theorem compactIntrinsicSupport_hasPositiveNormalOrientation_iff_ordinary_germ
    (f : D ⟶ compactCubicAdditiveSupportModel) :
    compactIntrinsicSupportHasPositiveNormalOrientation f ↔
      ∀ x : W, x ∈ Set.range regularCubicInclusion →
        (compactIntrinsicSupportStalkIso x).hom (compactIntrinsicSupportValueAtUnit f x) =
          N.presheaf.germ ⊤ (U.inclusion' x) (by trivial) compactCubicDivisorOrientation := by
  rw [compactIntrinsicSupport_hasPositiveNormalOrientation_iff_value]
  constructor
  · intro h x hx
    rw [h x hx, compactIntrinsicPositiveNormalValue_eq_germ]
  · intro h x hx
    apply (ConcreteCategory.bijective_of_isIso (compactIntrinsicSupportStalkIso x).hom).injective
    exact (h x hx).trans (compactIntrinsicPositiveNormalValue_eq_germ x).symm

/-- Checking the positive normal germ at each actual smooth divisor point
identifies the entire intrinsic support morphism. The stalks off the
divisor impose no further condition. -/
theorem compactIntrinsicSupport_hom_eq_of_regular_stalk_orientation
    (f : D ⟶ compactCubicAdditiveSupportModel)
    (hf : compactIntrinsicSupportHasPositiveNormalOrientation f) :
    f = compactNormalizedIntrinsicSupportIso.inv ≫
      (t.truncLEι 5).app compactCubicAdditiveSupportModel := by
  apply compactIntrinsicSupport_hom_eq_of_regular_orientation f
  let T := compactCubicAdditiveSupportModel
  let i : S ⟶ T := (t.truncLEι 5).app T
  let F := R.obj (H.obj T)
  let a := R.map q ≫ R.map (H.map f)
  let b := R.map p ≫ R.map (H.map i)
  change a = b
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V₀
  apply ConcreteCategory.hom_ext
  intro v
  refine TopCat.Presheaf.section_ext F V₀.unop _ _ (fun x hx => ?_)
  have he : (additiveStalk x).map a = (additiveStalk x).map b := by
    by_cases h : x ∈ Set.range regularCubicInclusion
    · exact hf x h
    · exact (regularTargetStalk_zero_off x h).eq_of_tgt _ _
  have ha := TopCat.Presheaf.stalkFunctor_map_germ_apply V₀.unop x hx a.hom v
  have hb := TopCat.Presheaf.stalkFunctor_map_germ_apply V₀.unop x hx b.hom v
  exact ha.symm.trans ((ConcreteCategory.congr_hom he _).trans hb)

#print axioms compactNormalizedIntrinsicSupportIso_deck
#print axioms compactIntrinsicSupport_hom_eq_of_regular_orientation
#print axioms compactIntrinsicSupport_hom_eq_of_regular_stalk_orientation
#print axioms compactIntrinsicSupport_hasPositiveNormalOrientation_iff_value
#print axioms compactIntrinsicPositiveNormalValue_eq_germ
#print axioms compactIntrinsicPositiveNormalValue_eq_local_thom
#print axioms compactIntrinsicSupport_hasPositiveNormalOrientation_iff_ordinary_germ

end

end MumfordUpstream.CubicNormalizedIntrinsicDeck
