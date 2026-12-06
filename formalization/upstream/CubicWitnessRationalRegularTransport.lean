import MumfordUpstream.CubicOrientedSupportRegularBetti
import MumfordUpstream.CubicWitnessRegularTopologicalThom
import MumfordUpstream.RationalHomeomorphicSupportReadout
import MumfordUpstream.CubicWitnessRegularConnected
import MumfordUpstream.CubicWitnessRegularLocalizationOrientation
import Mumford.ThomOpenBases
import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.AdditiveSingleShiftTransport
import MumfordUpstream.ClosedRationalNormalLineReadout
import MumfordUpstream.ClosedRationalLocallyConstantNormalization
import MumfordUpstream.CubicIntrinsicOrientedRelative
import MumfordUpstream.RelativeRationalComplex

/-! The rational support orientation transported to the actual
scheme-point pair used by the analytic residue. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveFiberStalk
open Mumford.ThomOpenBases
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology CubicRelativePurity
open CubicRegularAmbient CubicRegularDeligneOrientation RelativeSheafRationalComplex
open CubicOrientedDeligneComparison AdditiveGlobalDeck SupportedInjectiveCohomologyDeck CubicSupportDeligneComparison
open CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open CubicGeometricSupportBetti
open InvariantOpenDerivedSupportBetti
open OpenPushforwardGlobalReadout RelativeBettiDerivedOpenRestriction
open AdditiveClosedSingleReadout AdditiveSingleShiftTransport AdditiveOpenGlobalRectangle
open ClosedRationalNormalLineReadout AdditiveRationalAbsoluteHomeomorphism
open ClosedRationalLocallyConstantNormalization ClosedLocallyConstantBettiReadout
open ClosedGlobalTopNaturality LocallyConstantAbsoluteTarget
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev R := ModuleCat.of ℚ ℚ
private abbrev UR : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev V := ambientRegularOpen
private abbrev O := ambientComplement
private abbrev W := ambientRegularTop
private abbrev Y := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev D := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev S := cubicRegularTop
private abbrev T := witnessRegularLocalizationOpen
private abbrev U := (Opens.map V.inclusion').obj O
private abbrev hₐ : Y ≅ W := (TopCat.isoOfHomeo witnessRegularAmbientPointHomeomorph).symm
private abbrev h𝒹 : D ≅ S := (TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph).symm
private abbrev i : D ⟶ Y := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev j := regularCubicInclusion

local instance cubicWitnessTransportAmbientMetrizable : MetrizableSpace X := compactAmbient_metrizableSpace
local instance cubicWitnessTransportRegularMetrizable : MetrizableSpace W := inferInstanceAs (MetrizableSpace V)
local instance cubicWitnessTransportSchemeMetrizable : MetrizableSpace Y :=
  witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance cubicWitnessTransportAmbientOpenPara (U : Opens X) : ParacompactSpace U :=
  compactAmbient_open_paracompact U
local instance cubicWitnessTransportRegularOpenPara (U : Opens W) : ParacompactSpace U := by
  let : MetricSpace W := metrizableSpaceMetric W
  infer_instance
local instance cubicWitnessTransportRegularInsideOpenPara (U : Opens (TopCat.of V)) : ParacompactSpace U :=
  cubicWitnessTransportRegularOpenPara U
local instance cubicWitnessTransportSchemeOpenPara (U : Opens Y) : ParacompactSpace U := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  infer_instance
local instance cubicWitnessTransportSheafDerived (Z : TopCat.{0}) : HasDerivedCategory (A Z) :=
  HasDerivedCategory.standard _
local instance cubicWitnessTransportWDerived : HasDerivedCategory (A W) := HasDerivedCategory.standard _
local instance cubicWitnessTransportYDerived : HasDerivedCategory (A Y) := HasDerivedCategory.standard _
local instance cubicWitnessTransportXDerived : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance cubicWitnessTransportAddDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance cubicWitnessTransportRationalDerived (Z : TopCat.{0}) : HasDerivedCategory (RationalSheaves Z) :=
  HasDerivedCategory.standard _
local instance cubicWitnessTransportPAdd {B E : TopCat.{0}} (f : B ⟶ E) :
    (TopCat.Sheaf.pushforward Ab f).Additive := ⟨by intros; rfl⟩
local instance cubicWitnessTransportPExact (B E : TopCat.{0}) (e : B ≅ E) :
    (TopCat.Sheaf.pushforward Ab e.hom).IsEquivalence := (additivePushforwardEquivalence e).isEquivalence_functor
local instance cubicWitnessTransportPullbackAdditive :
    (V.isOpenEmbedding.sheafPullback Ab).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X V
private abbrev Fₛ (Z : TopCat.{0}) (O' : Opens Z) := sheafSectionsSupportedOutside Z O'
local instance cubicWitnessTransportSupportAdditive (Z : TopCat.{0}) (O' : Opens Z) :
    (Fₛ Z O').Additive where
  map_add {F G} f g := by
    apply (cancel_mono (Limits.kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev P {B E : TopCat.{0}} (f : B ⟶ E) := TopCat.Sheaf.pushforward Ab f
private abbrev Q (Z : TopCat.{0}) := DerivedCategory.Plus.Q (C := A Z)
private abbrev I (Z : TopCat.{0}) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex Z
private abbrev r (Z : TopCat.{0}) (O' : Opens Z) : CochainComplex.Plus (A Z) :=
  ((sheafSectionsSupportedOutside Z O').mapCochainComplexPlus).obj
    ⟨I Z,⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE Z⟩⟩
private abbrev M : CochainComplex.Plus (A W) :=
  ⟨((V.isOpenEmbedding.sheafPullback Ab).mapHomologicalComplex (.up ℤ)).obj
    (supportedInjectiveComplex X O),⟨0,by
      let : (I X).IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
      let : (Fₛ X O).Additive := cubicWitnessTransportSupportAdditive X O
      let : CochainComplex.IsStrictlyGE (supportedInjectiveComplex X O) 0 := by
        change CochainComplex.IsStrictlyGE
          (((Fₛ X O).mapHomologicalComplex (.up ℤ)).obj (I X)) 0
        infer_instance
      infer_instance⟩⟩
private abbrev q (Z : TopCat.{0}) := (rationalSheafForget Z).obj (constantRationalSheaf Z)
private abbrev S₂ (Z : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A Z) 2
private abbrev F := (P hₐ.hom).rightDerivedFunctorPlus
private abbrev Γ (Z : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z
local instance cubicWitnessTransportΓAdd (Z : TopCat.{0}) : (Γ Z).Additive := ⟨by intros; rfl⟩
private abbrev G (Z : TopCat.{0}) := (Γ Z).rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev B (Z : TopCat.{0}) := G Z ⋙ H

private theorem transportAmbientSquare : i ≫ hₐ.hom = h𝒹.hom ≫ j := by
  apply TopCat.ext
  intro y
  let x := witnessOriginalRegularPointHomeomorph.symm y
  have h := witnessRegularDivisorInclusion_points x
  rw [witnessOriginalRegularPointHomeomorph.apply_symm_apply] at h
  exact (witnessRegularAmbientPointHomeomorph.symm_apply_eq).2 h

private theorem transportComplement : (Opens.map hₐ.hom).obj U = T := by
  apply Opens.ext
  apply Set.ext
  intro x
  change ambientRegularOpen.inclusion' (witnessRegularAmbientPointHomeomorph.symm x) ∈ O ↔
    x ∈ (Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion))ᶜ
  have h := Set.ext_iff.mp witnessRegularAmbientPointHomeomorph_complement
    (witnessRegularAmbientPointHomeomorph.symm x)
  change witnessRegularAmbientPointHomeomorph (witnessRegularAmbientPointHomeomorph.symm x) ∈
    (Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion))ᶜ ↔
      ambientRegularOpen.inclusion' (witnessRegularAmbientPointHomeomorph.symm x) ∈ O at h
  rw [witnessRegularAmbientPointHomeomorph.apply_symm_apply] at h
  exact h.symm

private theorem iClosed : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion

private abbrev T₀ (Z : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A Z) 0
private abbrev F𝒹 := (P h𝒹.hom).rightDerivedFunctorPlus
private abbrev Fⱼ := (P j).rightDerivedFunctorPlus

private abbrev homeomorphicDivisorSingle := additiveRationalHomeomorphismSingle h𝒹

private def shiftedClosedLineImage :
    F.obj ((S₂ Y).obj ((P i).obj (q D))) ≅ (S₂ W).obj ((P j).obj (q S)) :=
  F.mapIso ((additiveClosedSingleTransport i iClosed 2).app (q D)).symm ≪≫
    (additiveDerivedDirectImageRectangleIso i j h𝒹.hom hₐ.hom transportAmbientSquare).app ((S₂ D).obj (q D)) ≪≫
    Fⱼ.mapIso (shiftSingleTransport h𝒹.hom homeomorphicDivisorSingle 2) ≪≫
    (additiveClosedSingleTransport j regularCubicInclusion_isClosedEmbedding 2).app (q S)

open CubicAlgebraicAmbient in
local instance transportCompactAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance transportRegularAmbientNonempty : Nonempty witnessRegularAmbientOver.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance transportRegularAmbientIntegral : IsIntegral witnessRegularAmbientOver.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private theorem basisW : ContractibleNeighborhoodBasis W := by
  have hY : ContractibleNeighborhoodBasis Y :=
    charted_contractibleOpenBasis (X := TopCat.of (schemeComplexPoints witnessRegularAmbientOver))
      (E := RegularSmoothness.NativeModel witnessRegularAmbientOver)
  exact contractibleNeighborhoodBasis_homeomorph hₐ hY

theorem witnessRegularAmbient_contractibleOpenBasis : ContractibleNeighborhoodBasis Y :=
  contractibleNeighborhoodBasis_homeomorph hₐ.symm basisW

private abbrev basisY := witnessRegularAmbient_contractibleOpenBasis

private abbrev eW := rationalOpenSupportIso X V O ambientComplement_le_regularOpen compactAmbient_contractibleOpenBasis basisW

private def eYOfOpen (T' : Opens Y) (p : (Opens.map hₐ.hom).obj U = T') :
    (Q W).obj (r W U) ≅ F.obj ((Q Y).obj (r Y T')) :=
  rationalHomeomorphicSupportIso hₐ U basisY basisW ≪≫ F.mapIso (eqToIso (congrArg (fun Z => (Q Y).obj (r Y Z)) p))

private abbrev eY := eYOfOpen T transportComplement

private abbrev Kᵣ := (rationalSheafPushforward j).obj (constantRationalSheaf S)
private abbrev Kᵣ' := (DerivedCategory.Plus.singleFunctor (RationalSheaves W) 2).obj Kᵣ
private abbrev eᵣ := rightDerivedSingleTransport (rationalSheafForget W)
  (Iso.refl ((rationalSheafForget W).obj Kᵣ)) 2

private def eReg : (Q W).obj M ≅ (S₂ W).obj ((P j).obj (q S)) :=
  compactRegularOrientedSingleIso ≪≫ eᵣ.symm ≪≫
    closedRationalNormalLineIso j regularCubicInclusion_isClosedEmbedding

/-- The rational orientation associated with the compact cubic on the
actual scheme-point regular ambient pair. -/
def witnessRationalRegularOrientation : (S₂ Y).obj ((P i).obj (q D)) ≅ (Q Y).obj (r Y T) :=
  ((additiveDerivedPushforwardEquivalence hₐ).fullyFaithfulFunctor).preimageIso
    (shiftedClosedLineImage ≪≫ eReg.symm ≪≫ eW ≪≫ eY)

private abbrev Vtop := relativeOpenSubspace (T : Set Y) (⊤ : Opens Y)
private def ambientRestriction :
    relativeSingularCohomology R X (O : Set X) 6 ⟶ relativeSingularCohomology R W (U : Set W) 6 :=
  relativeSingularCohomologyMap R V.inclusion' (A := (U : Set W)) (B := (O : Set X))
    (fun _ hx => hx) 6

private def homeomorphicRestrictionOnOpen (T' : Opens Y) (p : (Opens.map hₐ.hom).obj U = T') :
    relativeSingularCohomology R W (U : Set W) 6 ⟶ relativeSingularCohomology R Y (T' : Set Y) 6 :=
  relativeSingularCohomologyMap R hₐ.hom (A := (T' : Set Y)) (B := (U : Set W))
    (fun _ hx => (p.symm ▸ hx : _ ∈ (Opens.map hₐ.hom).obj U)) 6

private abbrev homeomorphicRestriction := homeomorphicRestrictionOnOpen T transportComplement

private abbrev JΓ := openPushforwardDerivedGlobalIso V
private abbrev FΓ := additiveDerivedGlobalPushforwardIso hₐ
private abbrev bOpen := relativeBettiToRestrictedDerivedSupportIso X ambientComplement_le_regularOpen
  compactAmbient_contractibleOpenBasis 6
private abbrev bW := relativeBettiDerivedSupportIso W U 6 basisW
private abbrev bY := relativeBettiDerivedSupportIso Y T 6 basisY

/-- On the actual open pair, the derived restriction of the compact
ambient support carries ordinary relative cochains by pullback. -/
theorem witnessRationalRegularAmbient_readout :
    let u := CubicOrientedDeligneComparison.compactRelativeRationalRegularRestriction
    UR.map u ≫ bOpen.hom ≫ H.map (JΓ.hom.app ((Q W).obj M)) ≫ (B W).map eW.hom =
      UR.map ambientRestriction ≫ bW.hom := by
  intro u
  let p := homologyMap (relativeCochainIso V O ℚ ⊤).hom 6
  let t := relativeCohomologyPresheafTopIso R W (U : Set W) 6
  have hu : u ≫ p = ambientRestriction ≫ t.inv := relativeCochainsOnOpen_top_restriction V O ℚ
  have h := rationalOpenSupportIso_Betti X V O ambientComplement_le_regularOpen
    compactAmbient_contractibleOpenBasis basisW 6
  change bOpen.hom ≫ H.map (JΓ.hom.app ((Q W).obj M)) ≫ (B W).map eW.hom =
    UR.map (p ≫ t.hom) ≫ bW.hom at h
  have h' : u ≫ (p ≫ t.hom) = ambientRestriction := by
    exact (Category.assoc u p t.hom).symm.trans
      ((congrArg (· ≫ t.hom) hu).trans
        ((Category.assoc ambientRestriction t.inv t.hom).trans
          ((congrArg (ambientRestriction ≫ ·) t.inv_hom_id).trans (Category.comp_id _))))
  rw [h,← UR.map_comp_assoc,h']

/-- The transport to scheme points uses the pullback on ordinary
relative cohomology of the literal geometric homeomorphism. -/
theorem witnessRationalRegularScheme_readout :
    bW.hom ≫ (B W).map eY.hom ≫ H.map (FΓ.hom.app ((Q Y).obj (r Y T))) =
      UR.map homeomorphicRestriction ≫ bY.hom := by
  have h (T' : Opens Y) (p : (Opens.map hₐ.hom).obj U = T') :
      bW.hom ≫ (B W).map (eYOfOpen T' p).hom ≫ H.map (FΓ.hom.app ((Q Y).obj (r Y T'))) =
        UR.map (homeomorphicRestrictionOnOpen T' p) ≫ (relativeBettiDerivedSupportIso Y T' 6 basisY).hom := by
    subst T'
    simp only [eYOfOpen,eqToIso_refl,Functor.mapIso_refl,Iso.trans_refl]
    exact rationalHomeomorphicSupportIso_Betti hₐ U basisY basisW 6
  exact h T transportComplement

#print axioms witnessRationalRegularOrientation
#print axioms witnessRationalRegularAmbient_readout
#print axioms witnessRationalRegularScheme_readout

private abbrev normalLine := (S₂ Y).obj ((P i).obj (q D))
private abbrev rationalSupport := (Q Y).obj (r Y T)

/-- The normal line of the actual regular divisor receives the
oriented ambient relative class in its genuine cochain model. -/
def witnessRegularRationalLineClass (x : compactWitnessIH4) : (B Y).obj normalLine :=
  (B Y).map witnessRationalRegularOrientation.inv
    (bY.hom (homeomorphicRestriction (ambientRestriction (compactOrientedAmbientRelative x))))

theorem witnessRegularRationalLineClass_Betti (x : compactWitnessIH4) :
    (B Y).map witnessRationalRegularOrientation.hom (witnessRegularRationalLineClass x) =
      bY.hom (homeomorphicRestriction (ambientRestriction (compactOrientedAmbientRelative x))) := by
  let e := (B Y).mapIso witnessRationalRegularOrientation
  exact e.inv_hom_id_apply _

/-- After removal of the open direct image and the geometric homeomorphism,
the same class is read by the compact model's oriented normal line. -/
theorem witnessRegularRationalLineClass_compact (x : compactWitnessIH4) :
    witnessRegularRationalLineClass x =
      (H.map (FΓ.hom.app normalLine))
        ((B W).map shiftedClosedLineImage.inv
          ((B W).map eReg.hom
            ((H.map (JΓ.hom.app ((Q W).obj M)))
              (bOpen.hom (compactRelativeRationalRegularRestriction
                (compactOrientedAmbientRelative x)))))) := by
  let e := witnessRationalRegularOrientation
  let a := CubicOrientedDeligneComparison.compactRelativeRationalRegularRestriction
  let k := H.map (JΓ.hom.app ((Q W).obj M))
  let t := H.map (FΓ.hom.app rationalSupport)
  let t₀ := H.map (FΓ.hom.app normalLine)
  let s := shiftedClosedLineImage
  let z := bOpen.hom (a (compactOrientedAmbientRelative x))
  let r₀ := (B W).map eReg.hom
  let A₀ := (B W).map eW.hom
  let A₁ := (B W).map eY.hom
  let V₀ := (B W).map s.inv
  let y := compactOrientedAmbientRelative x
  have h₀ : A₀ (k z) = bW.hom (ambientRestriction y) := by
    have h := congrArg (fun m :
      UR.obj (relativeSingularCohomology R X (O : Set X) 6) ⟶ (B W).obj ((Q W).obj (r W U)) =>
        m.hom y) witnessRationalRegularAmbient_readout
    exact h
  have h₁ : t (A₁ (A₀ (k z))) =
      bY.hom (homeomorphicRestriction (ambientRestriction y)) := by
    have h := congrArg (fun m :
      UR.obj (relativeSingularCohomology R W (U : Set W) 6) ⟶ (B Y).obj rationalSupport =>
        m.hom (ambientRestriction y)) witnessRationalRegularScheme_readout
    exact (congrArg (fun a => t (A₁ a)) h₀).trans h
  let E := (additiveDerivedPushforwardEquivalence hₐ).fullyFaithfulFunctor
  have hf : F.map e.inv = eY.inv ≫ eW.inv ≫ eReg.hom ≫ s.inv := by
    let se : F.obj normalLine ≅ F.obj rationalSupport := s ≪≫ eReg.symm ≪≫ eW ≪≫ eY
    have h : (additiveDerivedPushforwardEquivalence hₐ).functor.map (E.preimage se.inv) = se.inv :=
      E.map_preimage se.inv
    exact h.trans (by simp only [se,Iso.trans_inv,Iso.symm_inv,Category.assoc])
  have hn : (B W).map (F.map e.inv) ≫ t₀ = t ≫ (B Y).map e.inv := by
    change H.map ((G W).map (F.map e.inv)) ≫ H.map (FΓ.hom.app normalLine) =
      H.map (FΓ.hom.app rationalSupport) ≫ H.map ((G Y).map e.inv)
    rw [← H.map_comp,← H.map_comp]
    exact congrArg H.map (FΓ.hom.naturality e.inv)
  have hc : A₀ ≫ A₁ ≫ (B W).map (F.map e.inv) = r₀ ≫ V₀ := by
    rw [hf]
    simp only [A₀,A₁,r₀,V₀,Functor.map_comp,Category.assoc,Iso.hom_inv_id_map_assoc]
  change (B Y).map e.inv (bY.hom (homeomorphicRestriction
    (ambientRestriction (compactOrientedAmbientRelative x)))) = t₀ (V₀ (r₀ (k z)))
  rw [← h₁]
  have hu := ConcreteCategory.congr_hom hn (A₁ (A₀ (k z)))
  have hv := ConcreteCategory.congr_hom hc (k z)
  exact hu.symm.trans (congrArg t₀ hv)

#print axioms witnessRegularRationalLineClass_compact

private abbrev qD₂ := (S₂ D).obj (q D)
private abbrev qS₂ := (S₂ S).obj (q S)
private abbrev qD₀ := (T₀ D).obj (q D)
private abbrev qS₀ := (T₀ S).obj (q S)
private abbrev lineD := (additiveClosedSingleDerivedTopIso i iClosed 2).app (q D)
private abbrev lineS := (additiveClosedSingleDerivedTopIso j regularCubicInclusion_isClosedEmbedding 2).app (q S)
private abbrev deshiftD := additiveSingleDeshift D (q D) 2 4
private abbrev deshiftS := additiveSingleDeshift S (q S) 2 4
private abbrev σ := additiveDerivedSections_pushforwardIso h𝒹.hom
private abbrev h₄ := DerivedCategory.Plus.homologyFunctor Ab 4
private abbrev hd := shiftSingleTransport h𝒹.hom homeomorphicDivisorSingle 2
private abbrev Fᵣ := (P i).rightDerivedFunctorPlus
private abbrev k₀ := (additiveClosedSingleTransport i iClosed 2).app (q D)
private abbrev k₁ := (additiveClosedSingleTransport j regularCubicInclusion_isClosedEmbedding 2).app (q S)
private abbrev w₀ := (additiveDerivedDirectImageRectangleIso i j h𝒹.hom hₐ.hom transportAmbientSquare).app qD₂

/-- The closed direct-image comparison on the regular pair commutes
with reading the rational normal line on the smooth divisor. -/
theorem witnessShiftedClosedLineImage_readout :
    H.map ((G W).map shiftedClosedLineImage.hom) ≫ H.map lineS.hom ≫ deshiftS.hom =
    H.map (FΓ.hom.app normalLine) ≫ H.map lineD.hom ≫ deshiftD.hom ≫
      h₄.map (σ.inv.app qD₀ ≫ (G S).map homeomorphicDivisorSingle.hom) := by
  let θ := (additiveDerivedSections_pushforwardIso j).hom
  let ψ := (additiveDerivedSections_pushforwardIso i).hom
  let f := FΓ.hom
  have hR := additiveDerivedSections_pushforwardIso_rectangle i j h𝒹.hom hₐ.hom transportAmbientSquare qD₂
  change f.app (Fᵣ.obj qD₂) ≫ ψ.app qD₂ =
    (G W).map w₀.hom ≫ θ.app (F𝒹.obj qD₂) ≫ σ.hom.app qD₂ at hR
  have hθ : (G W).map (Fⱼ.map hd.hom) ≫ θ.app qS₂ =
      θ.app (F𝒹.obj qD₂) ≫ (G S).map hd.hom := θ.naturality hd.hom
  have hf : (G W).map (F.map k₀.inv) ≫ f.app (Fᵣ.obj qD₂) =
      f.app normalLine ≫ (G Y).map k₀.inv := f.naturality k₀.inv
  have h₀ : shiftedClosedLineImage.hom ≫ k₁.inv =
      F.map k₀.inv ≫ w₀.hom ≫ Fⱼ.map hd.hom := by
    unfold shiftedClosedLineImage
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,k₁.hom_inv_id,Category.comp_id]
    exact congrArg (fun a => F.map k₀.inv ≫ w₀.hom ≫ a) (Category.comp_id (Fⱼ.map hd.hom))
  have h₁ : lineS.hom = (G W).map k₁.inv ≫ θ.app qS₂ := by
    simp only [lineS,additiveClosedSingleDerivedTopIso,Iso.app_hom,Iso.symm_hom,Iso.trans_hom,NatTrans.comp_app,
      Functor.associator_hom_app,Functor.associator_inv_app,
      Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,Functor.whiskerLeft_app,
      Category.id_comp,Category.comp_id]
    rfl
  have h₂ : lineD.hom = (G Y).map k₀.inv ≫ ψ.app qD₂ := by
    simp only [lineD,additiveClosedSingleDerivedTopIso,Iso.app_hom,Iso.symm_hom,Iso.trans_hom,NatTrans.comp_app,
      Functor.associator_hom_app,Functor.associator_inv_app,
      Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,Functor.whiskerLeft_app,
      Category.id_comp,Category.comp_id]
    rfl
  have h₃ : (G W).map shiftedClosedLineImage.hom ≫ lineS.hom =
      f.app normalLine ≫ lineD.hom ≫ σ.inv.app (qD₂) ≫ (G S).map hd.hom := by
    rw [h₁,← (G W).map_comp_assoc,h₀,h₂]
    simp only [Functor.map_comp,Category.assoc,hθ]
    have h := congrArg (· ≫ σ.inv.app qD₂) hR
    simp only [Category.assoc,Iso.hom_inv_id_app,Category.comp_id] at h
    rw [← reassoc_of% h,reassoc_of% hf]
  rw [← H.map_comp_assoc,h₃]
  simp only [H.map_comp,Category.assoc]
  have hn := additiveSingleDeshift_transport h𝒹.hom homeomorphicDivisorSingle 2 4
  change H.map ((G S).map hd.hom) ≫ deshiftS.hom =
      H.map (σ.hom.app qD₂) ≫ deshiftD.hom ≫
        h₄.map (σ.inv.app qD₀ ≫ (G S).map homeomorphicDivisorSingle.hom) at hn
  rw [hn]
  have hs : H.map (σ.inv.app qD₂) ≫ H.map (σ.hom.app qD₂) ≫ deshiftD.hom = deshiftD.hom :=
    (H.mapIso (σ.app qD₂)).inv_hom_id_assoc _
  rw [reassoc_of% hs]

#print axioms witnessShiftedClosedLineImage_readout

local instance witnessReadoutCompactMetrizable : MetrizableSpace CompactWitness :=
  letI : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
local instance witnessReadoutTopRegularMetrizable : MetrizableSpace S :=
  inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
local instance witnessReadoutSchemeRegularMetrizable : MetrizableSpace D :=
  witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessReadoutTopRegularCharted :
    ChartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S :=
  witnessOriginalRegularPointHomeomorph.symm.chartedSpace
local instance witnessReadoutTopRegularPath : LocallyPathConnectedSpace S :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S
local instance witnessReadoutSchemeRegularPath : LocallyPathConnectedSpace D :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)
local instance witnessReadoutTopRegularContractible : StronglyLocallyContractibleSpace S :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S
local instance witnessReadoutSchemeRegularContractible : StronglyLocallyContractibleSpace D :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)

private abbrev absS := additiveRationalAbsoluteBetti S 4
private abbrev absD := additiveRationalAbsoluteBetti D 4

/-- The ordinary rational cohomology carried by the normal line of the
actual regular scheme-point pair. -/
def witnessRegularRationalNormalLineToOrdinary :
    (B Y).obj normalLine ≅ UR.obj (Basic.singularCohomology R D 4) :=
  H.mapIso lineD ≪≫ deshiftD ≪≫ absD

private theorem compactNormalLine_readout :
    (B W).map eReg.hom ≫ H.map lineS.hom ≫ deshiftS.hom ≫ absS.hom =
    (B W).map compactRegularOrientedSingleIso.hom ≫ compactNormalLineBettiReadout.hom := by
  let e := compactRegularOrientedSingleIso
  let h := closedRationalNormalLineIso_readout j regularCubicInclusion_isClosedEmbedding
  let f := compactWitnessRegularInclusion
  let I := injectiveResolution (constantRationalSheaf S)
  have hBetti : totalBettiSheafIso (𝟙 S) I 4 = totalBettiSheafIso f I 4 := by
    apply Iso.ext
    exact (totalBettiSheafIso_normalized_top (𝟙 S) I 4).trans
      (totalBettiSheafIso_normalized_top f I 4).symm
  let Abs := UR.mapIso (totalBettiSheafIso (𝟙 S) I 4).symm
  let Abs' := UR.mapIso (totalBettiSheafIso f I 4).symm
  let k := (closedRationalNormalLineIso j regularCubicInclusion_isClosedEmbedding).hom
  let q₀ := (G S ⋙ h₄).map (rationalConstantToAdditiveSingle S).inv
  let q₁ := (MumfordUpstream.RationalAdditivePushforwardGlobal.rationalAdditiveGlobalCohomology S 4
    (constantRationalComplex S)).hom
  let W₀ := (MumfordUpstream.RationalAdditivePushforwardGlobal.rationalAdditiveGlobalCohomology W 6 Kᵣ').hom
  let v := (rationalRegularDivisorCohomologyIso j regularCubicInclusion_isClosedEmbedding).hom
  have h₀ : absS.hom = q₀ ≫ q₁ ≫ Abs.hom := rfl
  have h₁ : (B W).map k ≫ H.map lineS.hom ≫ deshiftS.hom ≫ q₀ ≫ q₁ = W₀ ≫ UR.map v := h
  have h₂ : Abs.hom = Abs'.hom := congrArg (fun z => (UR.mapIso z.symm).hom) hBetti
  have h₃ : (B W).map k ≫ H.map lineS.hom ≫ deshiftS.hom ≫ absS.hom =
      W₀ ≫ UR.map (v ≫ (totalBettiSheafIso f I 4).inv) := by
    calc
      _ = ((B W).map k ≫ H.map lineS.hom ≫ deshiftS.hom ≫ q₀ ≫ q₁) ≫ Abs.hom := by
        rw [h₀]
        simp only [Category.assoc]
      _ = _ := by
        rw [h₁,h₂,Category.assoc,UR.map_comp] <;> rfl
  change (B W).map (e.hom ≫ eᵣ.inv ≫ k) ≫
      H.map lineS.hom ≫ deshiftS.hom ≫ absS.hom = _
  rw [(B W).map_comp_assoc,(B W).map_comp_assoc,h₃]
  rfl

private abbrev ordinaryPullback :=
  Functor.singularCohomologyPullback R h𝒹.hom 4

private theorem normalLineHomeomorphism_readout :
    (B W).map shiftedClosedLineImage.inv ≫ H.map (FΓ.hom.app normalLine) ≫
      witnessRegularRationalNormalLineToOrdinary.hom =
    H.map lineS.hom ≫ deshiftS.hom ≫ absS.hom ≫ UR.map ordinaryPullback := by
  let t := (B W).mapIso shiftedClosedLineImage
  let w := h₄.map (σ.inv.app qD₀ ≫ (G S).map homeomorphicDivisorSingle.hom)
  let d := H.map lineD.hom ≫ deshiftD.hom
  let s := H.map lineS.hom ≫ deshiftS.hom
  let f := H.map (FΓ.hom.app normalLine)
  let m := UR.map ordinaryPullback
  let n := UR.map (Functor.singularCohomologyPullback R h𝒹.inv 4)
  have h : t.hom ≫ s = f ≫ d ≫ w := by
    have hh := witnessShiftedClosedLineImage_readout
    change t.hom ≫ H.map lineS.hom ≫ deshiftS.hom =
      f ≫ H.map lineD.hom ≫ deshiftD.hom ≫ w at hh
    exact hh.trans (congrArg (f ≫ ·) (Category.assoc _ _ _).symm)
  have h' : s = t.inv ≫ f ≫ d ≫ w := by
    exact (t.inv_hom_id_assoc _).symm.trans (congrArg (t.inv ≫ ·) h)
  have hW : w ≫ absS.hom = absD.hom ≫ n := additiveRationalAbsoluteBetti_homeomorphism h𝒹 4
  have hN : n ≫ m = 𝟙 _ := by
    rw [← UR.map_comp,← Functor.singularCohomologyPullback_comp,h𝒹.hom_inv_id,
      Functor.singularCohomologyPullback_id,UR.map_id]
  change t.inv ≫ f ≫ (d ≫ absD.hom) = s ≫ absS.hom ≫ m
  rw [h']
  simp only [Category.assoc]
  rw [reassoc_of% hW,hN,Category.comp_id]

/-- The rational class transported from compact relative cohomology
has the original ordinary intersection-cohomology restriction. -/
theorem witnessRegularRationalLineClass_ordinary (x : compactWitnessIH4) :
    witnessRegularRationalNormalLineToOrdinary.hom (witnessRegularRationalLineClass x) =
      ordinaryPullback (compactWitnessIH4ToRegularBetti x) := by
  let y := compactOrientedAmbientRelative x
  let u := compactRelativeRationalRegularRestriction y
  let z := bOpen.hom u
  let k := H.map (JΓ.hom.app ((Q W).obj M))
  let a := (B W).map eReg.hom
  let v := (B W).map shiftedClosedLineImage.inv
  let f := H.map (FΓ.hom.app normalLine)
  let r := witnessRegularRationalNormalLineToOrdinary.hom
  have h := witnessRegularRationalLineClass_compact x
  change witnessRegularRationalLineClass x = f (v (a (k z))) at h
  have hY := congrArg (fun m : (B W).obj ((S₂ W).obj ((P j).obj (q S))) ⟶
    UR.obj (Basic.singularCohomology R D 4) => m.hom (a (k z))) normalLineHomeomorphism_readout
  have hW := congrArg (fun m : (B W).obj ((Q W).obj M) ⟶
    UR.obj (Basic.singularCohomology R S 4) => m.hom (k z)) compactNormalLine_readout
  have hV := congrArg (fun m :
      UR.obj ((relativeCohomologyPresheaf R X (O : Set X) 6).obj (op (⊤ ⊓ V))) ⟶
        UR.obj (Basic.singularCohomology R S 4) => m.hom u) compactRegularRationalResidueComparison_open
  have hx := compactRegularRationalResidueComparison_oriented x
  exact (congrArg r h).trans (hY.trans ((congrArg ordinaryPullback hW).trans
    ((congrArg ordinaryPullback hV.symm).trans (congrArg ordinaryPullback hx))))

#print axioms witnessRegularRationalLineClass_ordinary

private abbrev βQ := closedRationalLocallyConstantBetti i iClosed 2 4
private abbrev Dtop := TopCat.of (⊤ : Opens D)
private abbrev topOrd := Functor.singularCohomologyPullback R (Opens.inclusionTopIso D).hom 4
private abbrev ε := (S₂ Y).mapIso ((P i).mapIso (rationalToLocallyConstantLine D))

/-- The native rational input to the global residue comparison. -/
def witnessRegularRationalOrdinaryClass (x : compactWitnessIH4) : Basic.singularCohomology R Dtop 4 :=
  topOrd (ordinaryPullback (compactWitnessIH4ToRegularBetti x))

/-- Its relative cochain class on the actual top open of the regular
scheme-point ambient. -/
def witnessRegularRationalRelativeClass (x : compactWitnessIH4) :
    (relativeCohomologyPresheaf R Y (T : Set Y) 6).obj (op ⊤) :=
  (relativeCohomologyPresheafTopIso R Y (T : Set Y) 6).inv
    (homeomorphicRestriction (ambientRestriction (compactOrientedAmbientRelative x)))

/-- The rational coefficient realization uses the transported ordinary
class and the transported relative class of the same intersection
cohomology element. -/
theorem witnessRegularRationalLineClass_locallyConstant
    (hAbs : (rationalAbsoluteTargetIso D 4).hom =
      h₄.map ((derivedGlobalTopIso D).hom.app qD₀) ≫ absD.hom ≫ UR.map topOrd ≫
        (rationalBettiToLocallyConstant D 4).hom) (x : compactWitnessIH4) :
    (B Y).map (ε.inv ≫ witnessRationalRegularOrientation.hom)
      (βQ.hom (witnessRegularRationalOrdinaryClass x)) =
    ((relativeBettiToDerivedSingularSupport Y T ℚ 6 ≪≫
      (B Y).mapIso (rationalDerivedSingularSupportToInjective Y basisY T)).hom
      (witnessRegularRationalRelativeClass x)) := by
  let p := (B Y).mapIso ε
  let q := witnessRegularRationalLineClass x
  let b := witnessRationalRegularOrientation
  let z := homeomorphicRestriction (ambientRestriction (compactOrientedAmbientRelative x))
  let y := witnessRegularRationalOrdinaryClass x
  have hc : p.hom ≫ βQ.inv =
      witnessRegularRationalNormalLineToOrdinary.hom ≫ UR.map topOrd := by
    have h := closedRationalLocallyConstantBetti_normalized i iClosed hAbs
    change p.hom ≫ βQ.inv = H.map lineD.hom ≫ deshiftD.hom ≫ absD.hom ≫ UR.map topOrd at h
    change p.hom ≫ βQ.inv = (H.map lineD.hom ≫ deshiftD.hom ≫ absD.hom) ≫ UR.map topOrd
    exact h.trans ((Category.assoc _ _ _).trans (congrArg (H.map lineD.hom ≫ ·) (Category.assoc _ _ _))).symm
  have ho := witnessRegularRationalLineClass_ordinary x
  have h₀ : βQ.inv (p.hom q) = y := by
    have h := ConcreteCategory.congr_hom hc q
    exact h.trans (congrArg (fun t => topOrd t) ho)
  have hy : βQ.hom y = p.hom q := by
    exact (congrArg (fun t => βQ.hom t) h₀).symm.trans (βQ.inv_hom_id_apply (p.hom q))
  have hs := rationalDerivedSingularSupportToInjective_Betti Y basisY T 6
  let d := relativeCohomologyPresheafTopIso R Y (T : Set Y) 6
  let bb := relativeBettiToDerivedSingularSupport Y T ℚ 6 ≪≫
      (B Y).mapIso (rationalDerivedSingularSupportToInjective Y basisY T)
  have hR : bb.hom (d.inv z) = bY.hom z := by
    have hz := congrArg (fun m : UR.obj ((relativeCohomologyPresheaf R Y (T : Set Y) 6).obj (op ⊤)) ⟶
      (B Y).obj rationalSupport => m.hom (d.inv z)) hs
    change bb.hom (d.inv z) = bY.hom (d.hom (d.inv z)) at hz
    exact hz.trans (congrArg bY.hom (d.inv_hom_id_apply z))
  change (B Y).map (ε.inv ≫ b.hom) (βQ.hom y) = bb.hom (d.inv z)
  rw [hy,(B Y).map_comp]
  change (B Y).map b.hom (p.inv (p.hom q)) = _
  rw [p.hom_inv_id_apply,hR]
  exact witnessRegularRationalLineClass_Betti x

#print axioms witnessRegularRationalLineClass_locallyConstant

private abbrev ℂm := ModuleCat.of ℂ ℂ
private abbrev Ytop := TopCat.of (⊤ : Opens Y)
private abbrev Utop := relativeOpenSubspace (T : Set Y) (⊤ : Opens Y)

private def relativeRegularTopIso (K : Type) [Field K] :
    relativeSingularCohomology (ModuleCat.of K K) W (U : Set W) 6 ≅
      relativeSingularCohomology (ModuleCat.of K K) Ytop Utop 6 :=
  witnessRegularAmbientSchemeRelativeIso K 6 ≪≫
    (relativeCohomologyPresheafTopIso (ModuleCat.of K K) Y (T : Set Y) 6).symm

private theorem relativeRegularTopIso_coefficient (x : relativeSingularCohomology R W (U : Set W) 6) :
    (relativeRegularTopIso ℂ).inv
      (rationalToComplexRelativeCohomology Ytop Utop 6 ((relativeRegularTopIso ℚ).hom x)) =
    rationalToComplexRelativeCohomology W (U : Set W) 6 x := by
  let p (K : Type) [Field K] := relativeCohomologyPresheafTopIso (ModuleCat.of K K) Y (T : Set Y) 6
  let q (K : Type) [Field K] := witnessRegularAmbientSchemeRelativeIso K 6
  let h₁ := rationalToComplexRelativeCohomology_pullback hₐ.hom
    (A := (T : Set Y)) (B := (U : Set W))
    (fun _ hz => (transportComplement.symm ▸ hz : _ ∈ (Opens.map hₐ.hom).obj U)) 6 x
  let h₂ := rationalToComplexRelativeCohomology_pullback (⊤ : Opens Y).inclusion'
    (A := Utop) (B := (T : Set Y)) (fun _ hz => hz) 6 ((q ℚ).hom x)
  have hc : rationalToComplexRelativeCohomology Ytop Utop 6 ((p ℚ).inv ((q ℚ).hom x)) =
      (p ℂ).inv (rationalToComplexRelativeCohomology Y (T : Set Y) 6 ((q ℚ).hom x)) := h₂
  have hq : rationalToComplexRelativeCohomology Y (T : Set Y) 6 ((q ℚ).hom x) =
      (q ℂ).hom (rationalToComplexRelativeCohomology W (U : Set W) 6 x) := h₁
  change (q ℂ).inv ((p ℂ).hom
      (rationalToComplexRelativeCohomology Ytop Utop 6 ((p ℚ).inv ((q ℚ).hom x)))) = _
  rw [hc,(p ℂ).inv_hom_id_apply,hq,(q ℂ).hom_inv_id_apply]

/-- Read a residue computed on the top open of the scheme-point pair
in the original topological normal pair. -/
def witnessRegularResidueFromTop
    (L : Basic.singularCohomology ℂm Dtop 4 →ₗ[ℂ] relativeSingularCohomology ℂm Ytop Utop 6) :
    Basic.singularCohomology ℂm D 4 →ₗ[ℂ] relativeSingularCohomology ℂm W (U : Set W) 6 :=
  (relativeRegularTopIso ℂ).inv.hom.comp
    (L.comp (Functor.singularCohomologyPullback ℂm (Opens.inclusionTopIso D).hom 4).hom)

theorem witnessRegularResidueFromTop_normalized
    (L : Basic.singularCohomology ℂm Dtop 4 →ₗ[ℂ] relativeSingularCohomology ℂm Ytop Utop 6)
    (a : ℂ) (ha : a ≠ 0)
    (hL : ∀ x : compactWitnessIH4,
      L (rationalToComplexCohomology Dtop 4 (witnessRegularRationalOrdinaryClass x)) =
        a • rationalToComplexRelativeCohomology Ytop Utop 6 (witnessRegularRationalRelativeClass x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : compactWitnessIH4,
      witnessRegularResidueFromTop L
        (rationalToComplexCohomology D 4 (ordinaryPullback (compactWitnessIH4ToRegularBetti x))) =
      c • rationalToComplexRelativeCohomology W (U : Set W) 6
        (ambientRestriction ((compactIntrinsicIH4RelativeGermKernelEquiv x).val)) := by
  obtain ⟨q,hq,hQ⟩ := compactOrientedAmbientRelative_scalar
  refine ⟨a * (q : ℂ),mul_ne_zero ha (Rat.cast_ne_zero.mpr hq),fun x => ?_⟩
  let y := ambientRestriction (compactOrientedAmbientRelative x)
  have ho := ConcreteCategory.congr_hom
    (rationalToComplexCohomology_naturality (Opens.inclusionTopIso D).hom 4)
    (ordinaryPullback (compactWitnessIH4ToRegularBetti x))
  change rationalToComplexCohomology Dtop 4 (witnessRegularRationalOrdinaryClass x) =
    Functor.singularCohomologyPullback ℂm (Opens.inclusionTopIso D).hom 4
      (rationalToComplexCohomology D 4 (ordinaryPullback (compactWitnessIH4ToRegularBetti x))) at ho
  change (relativeRegularTopIso ℂ).inv
    (L (Functor.singularCohomologyPullback ℂm (Opens.inclusionTopIso D).hom 4
      (rationalToComplexCohomology D 4 (ordinaryPullback (compactWitnessIH4ToRegularBetti x))))) = _
  rw [← ho,hL x,map_smul]
  change a • (relativeRegularTopIso ℂ).inv
    (rationalToComplexRelativeCohomology Ytop Utop 6 ((relativeRegularTopIso ℚ).hom y)) = _
  rw [relativeRegularTopIso_coefficient]
  change a • rationalToComplexRelativeCohomology W (U : Set W) 6
      (ambientRestriction (compactOrientedAmbientRelative x)) = _
  let u := ambientRestriction ((compactIntrinsicIH4RelativeGermKernelEquiv x).val)
  have hW : ambientRestriction (compactOrientedAmbientRelative x) = q • u := by
    rw [hQ x]
    exact ambientRestriction.hom.map_smul q _
  let z : relativeSingularCohomology ℂm W (U : Set W) 6 :=
    rationalToComplexRelativeCohomology W (U : Set W) 6 u
  have hC : rationalToComplexRelativeCohomology W (U : Set W) 6 (q • u) = (q : ℂ) • z :=
    (rationalToComplexRelativeCohomology W (U : Set W) 6).hom.map_smul q u
  rw [hW,hC]
  exact smul_smul a (q : ℂ) z

#print axioms witnessRegularResidueFromTop_normalized

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
