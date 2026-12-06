import MumfordUpstream.CubicWitnessRegularLogComplement
import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.AnalyticCartierOrdinaryInclusion
import MumfordUpstream.PositiveShortExactCochainSequence
import MumfordUpstream.PositiveSignedResidueShift
import MumfordUpstream.RegularCartierLogDegreeZero

/-! The analytic residue sequence for the original regular ambient pair,
with the third complex in its usual signed degree placement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient AlgebraicExteriorModuleSheaf
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev V := witnessOriginalComplementOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev i := witnessRegularDivisorInclusion
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev I := i.left.ker
private abbrev J := I.subschemeι
private abbrev hJ := witnessOriginalRegularLogBoundary_invertible
private abbrev hDisjoint := witnessOriginalRegularLog_disjoint
private abbrev P := TopCat.Sheaf.pushforward Ab (schemeComplexPointsFunctor.map i)

local instance analyticResidueAmbientNonempty : Nonempty Y.left :=
  Nonempty.map i.left (inferInstance : Nonempty D.left)
local instance analyticResidueCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance analyticResidueAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance analyticResidueClosedPushZero : P.PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev M (q : ℕ) := analyticCartierLogOrdinaryTermMap j J hJ hDisjoint q
private abbrev A (q : ℕ) := analyticCartierLogAdditiveTerm (Y := Y) J hJ q
private abbrev stalk (x : W) := TopCat.Sheaf.forget Ab W ⋙ TopCat.Presheaf.stalkFunctor Ab x

variable [∀ q, Mono (M q)]
  (hd : ∀ (q : ℕ) (x : W) (s : (stalk x).obj (A q)),
    ∃ t : (stalk x).obj (A (q+1)),
      (stalk x).map (M (q+1)) t =
        (stalk x).map (M q ≫ (analyticOpenHolomorphicCochains j).d q (q+1)) s)

abbrev witnessRegularAnalyticLogCochains :=
  analyticCartierLogCochain j J hJ hDisjoint hd

abbrev witnessRegularAnalyticOrdinaryLogInclusion :=
  analyticCartierOrdinaryInclusion j J hJ hDisjoint hd

abbrev witnessRegularAnalyticClosedCochains :=
  (P.mapHomologicalComplex (.up ℕ)).obj (analyticOrdinaryHolomorphicCochains D)

private abbrev O := analyticOrdinaryHolomorphicCochains Y
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a₀ := witnessRegularAnalyticOrdinaryLogInclusion hd

theorem witnessRegularAnalyticOrdinaryLogInclusion_f_zero_isIso : IsIso ((a₀ hd).f 0) := by
  letI : IsIso (regularToCartierLogModule Y J 0 hJ) :=
    regularToSmoothCartierLogModule_zero_isIso (E := (⊤ : Y.left.IdealSheafData))
      i.left hJ witnessRegularCartierResidueBasis
  change IsIso (analyticCartierOrdinaryInclusionTerm (Y := Y) J hJ 0)
  unfold analyticCartierOrdinaryInclusionTerm
  infer_instance

variable (r : ∀ q : ℕ, (L hd).X (q+1) ⟶ K.X q)
  (hr₀ : (L hd).d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, (L hd).d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, (a₀ hd).f (q+1) ≫ r q = 0)

private abbrev rowSequence :=
  SignedResidueCochainSequence.sequence O (L hd) K (a₀ hd) r hr₀ hr har
private abbrev pos :=
  positiveShortExactSequence (rowSequence hd r hr₀ hr har)
private abbrev shiftIso := SignedResidueCochainSequence.positiveShiftedResidueIso K

def witnessRegularAnalyticResidueSequence :
    ShortComplex (CochainComplex.Plus (W.Sheaf Ab)) :=
  ShortComplex.mk (pos hd r hr₀ hr har).f ((pos hd r hr₀ hr har).g ≫ shiftIso.inv) (by
    rw [← Category.assoc,(pos hd r hr₀ hr har).zero,zero_comp])

theorem witnessRegularAnalyticResidueSequence_shortExact
    (hRows : ∀ q, (ShortComplex.mk ((a₀ hd).f (q+1)) (r q) (har q)).ShortExact) :
    ((witnessRegularAnalyticResidueSequence hd r hr₀ hr har).map (CochainComplex.Plus.ι _)).ShortExact := by
  let S := pos hd r hr₀ hr har
  let F := CochainComplex.Plus.ι (W.Sheaf Ab)
  let T := witnessRegularAnalyticResidueSequence hd r hr₀ hr har
  have hS := positiveShortExactSequence_shortExact (rowSequence hd r hr₀ hr har)
    (SignedResidueCochainSequence.sequence_shortExact O (L hd) K (a₀ hd) r hr₀ hr har
      (witnessRegularAnalyticOrdinaryLogInclusion_f_zero_isIso hd) hRows)
  let e := F.mapIso shiftIso.symm
  have hT : S.map F ≅ T.map F := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by change 𝟙 _ ≫ F.map S.f = F.map S.f ≫ 𝟙 _; rw [Category.id_comp,Category.comp_id])
    (by change 𝟙 _ ≫ F.map (S.g ≫ shiftIso.inv) = F.map S.g ≫ F.map shiftIso.inv
        rw [Category.id_comp,F.map_comp])
  exact ShortComplex.shortExact_of_iso hT hS

#print axioms witnessRegularAnalyticResidueSequence_shortExact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
