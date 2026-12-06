import MumfordUpstream.RationalCurveFiniteParameter
import MumfordUpstream.RationalCurveHilbertLoci
import MumfordUpstream.FiniteEtaleRationalCurveFamily
import MumfordUpstream.ComplexHilbertProjectivePresentation
import MumfordUpstream.GaussianRelativeProjectiveHilbert
import MumfordUpstream.ProjectiveLineRationalConnectivity
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.ExactSegrePresentation
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme

/-! A rational curve connects a complex point with the generic point of
a rationally connected smooth projective variety over a finite extension
of its function field. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison (projectivePresentationOver)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev base := Over.mk (𝟙 ProjectiveSpace.complexBase)
private abbrev line := compactPeriodParameterLine

private local instance : IsProper line.hom := parameterLineVariety.presentation.isProper
private local instance : Smooth line.hom := parameterLineVariety.presentation.smooth
private local instance (X : Variety) : IsProper X.toOver.hom := X.presentation.isProper
private local instance (X : Variety) : IsIntegral X.toOver.left := X.property

private def toBase (X : Over ProjectiveSpace.complexBase) : X ⟶ base :=
  Over.homMk X.hom (Category.comp_id _)

private def hilbertPresentation (X : Variety) : Has.Core.ProjectivePresentation X.toOver :=
  projectivePresentationOver X base (toBase X.toOver)
    (MorphismProperty.id_mem (W := @IsSeparated) _)

def genericPointOver (X : Variety) (K : Type) [Field K]
    (e : X.carrier.residueField (genericPoint X.carrier) →+* K) :
    Over ProjectiveSpace.complexBase :=
  Over.mk ((Spec.map (CommRingCat.ofHom e) ≫
    X.carrier.fromSpecResidueField (genericPoint X.carrier)) ≫ X.toOver.hom)

def genericPointLift (X : Variety) (K : Type) [Field K]
    (e : X.carrier.residueField (genericPoint X.carrier) →+* K) :
    genericPointOver X K e ⟶ X.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom e) ≫
    X.carrier.fromSpecResidueField (genericPoint X.carrier)) rfl

private theorem exists_dominatingPencil (X : Variety) (hX : RationallyConnected X) :
    ∃ (B : Has.Core.ProjectivePresentation (line ⨯ X.toOver)) (q : Polynomial ℚ)
      (H : Loci.Core.HilbertHomLoci line X.toOver B 1 (fun _ => q))
      (y : schemeComplexPoints X.toOver),
      IsDominant (fixedEndpointEvaluation H (finiteParameterPoint 0)
        (reciprocalParameterPoint 0) y).left := by
  obtain ⟨B, _⟩ := ExactSegrePresentation.Core.exists_segrePresentation
    (hilbertPresentation parameterLineVariety) (hilbertPresentation X)
  let H (q : Polynomial ℚ) := Classical.choice
    (exists_hilbertHomLoci_fixed_presentation line X.toOver B q)
  obtain ⟨U, hU, hConnect⟩ := hX
  obtain ⟨y, _, q, hD⟩ := exists_dominant_fixedEndpointEvaluation (L := line) B H
    (finiteParameterPoint 0) (reciprocalParameterPoint 0) U hU hConnect
  exact ⟨B, q, H q, y, hD⟩

/-- The source line and its two marked points are the actual schemes
in the definition of rational connectedness. -/
theorem exists_rationalCurve_through_genericPoint (X : Variety) (hX : RationallyConnected X) :
    ∃ (y : schemeComplexPoints X.toOver) (K : Type) (_ : Field K)
      (e : X.carrier.residueField (genericPoint X.carrier) →+* K)
      (F : genericPointOver X K e ⨯ line ⟶ X.toOver), e.Finite ∧
      Limits.prod.lift (𝟙 (genericPointOver X K e))
        (toBase (genericPointOver X K e) ≫ finiteParameterPoint 0) ≫ F =
          genericPointLift X K e ∧
      Limits.prod.lift (𝟙 (genericPointOver X K e))
        (toBase (genericPointOver X K e) ≫ reciprocalParameterPoint 0) ≫ F =
          toBase (genericPointOver X K e) ≫ y := by
  obtain ⟨B, q, H, y, hD⟩ := exists_dominatingPencil X hX
  obtain ⟨K, hK, e, a, he, ha⟩ := exists_finiteExtension_fixedEndpointParameter H
    (finiteParameterPoint 0) (reciprocalParameterPoint 0) y hD
  let T := genericPointOver X K e
  let u := finiteParameterPoint 0
  let v := reciprocalParameterPoint 0
  let E := fixedEndpointEvaluation H u v y
  let F := Limits.pullback (evaluateUniversalMorphism H v 0) y
  let z : T ⟶ F := Over.homMk a (by
    change a ≫ F.hom = _
    rw [← E.w, ← Category.assoc, ha]
    rfl)
  let c := z ≫ pullback.fst (evaluateUniversalMorphism H v 0) y
  let family := Limits.prod.map c (𝟙 line) ≫ universalMorphism H 0
  refine ⟨y, K, hK, e, family, he, ?_, ?_⟩
  · calc
      _ = c ≫ evaluateUniversalMorphism H u 0 :=
        (evaluateUniversalMorphism_at_family H c u 0).symm
      _ = _ := by
        apply Over.OverMorphism.ext
        change (a ≫ (pullback.fst (evaluateUniversalMorphism H v 0) y).left) ≫
          (evaluateUniversalMorphism H u 0).left = _
        rwa [Category.assoc]
  · have h : z ≫ pullback.snd (evaluateUniversalMorphism H v 0) y = toBase T := by
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (z ≫ pullback.snd _ _).w
    calc
      _ = c ≫ evaluateUniversalMorphism H v 0 :=
        (evaluateUniversalMorphism_at_family H c v 0).symm
      _ = (z ≫ pullback.snd (evaluateUniversalMorphism H v 0) y) ≫ y := by
        simp only [c, Category.assoc, pullback.condition]
      _ = _ := by rw [h]

/-- A rationally connected variety admits a two-pointed family of
projective lines over a nonempty open. The parameter is finite étale
over the open and embeds into a smooth projective ambient product. -/
theorem exists_finiteEtale_rationalCurveFamily (X : Variety) (hX : RationallyConnected X) :
    ∃ (y : schemeComplexPoints X.toOver) (U : X.toOver.left.Opens)
      (T : Over ProjectiveSpace.complexBase) (π : T ⟶ Over.mk (U.ι ≫ X.toOver.hom))
      (A : Variety) (k : T ⟶ A.toOver ⨯ X.toOver) (F : T ⨯ line ⟶ X.toOver),
      genericPoint X.toOver.left ∈ U ∧ IsIntegral T.left ∧ IsFinite π.left ∧ Etale π.left ∧
      IsImmersion k.left ∧ (k ≫ (prod.snd : A.toOver ⨯ X.toOver ⟶ X.toOver) =
        π ≫ rationalCurveOpenInclusion (X := X.toOver) U) ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ finiteParameterPoint 0) ≫ F =
        π ≫ rationalCurveOpenInclusion (X := X.toOver) U ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ reciprocalParameterPoint 0) ≫ F =
        rationalCurveBaseMap T ≫ y := by
  obtain ⟨B, q, H, y, hD⟩ := exists_dominatingPencil X hX
  obtain ⟨U, T, π, k, F, hU, hT, hFinite, hEt, hk, hp, hZero, hInf⟩ :=
    exists_finiteEtale_fixedEndpointFamily H (finiteParameterPoint 0) (reciprocalParameterPoint 0)
      y hD
  let P := absoluteComplexHilbertPresentation (Classical.choice H.projective)
  let A := OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme.CM.Construction.projectiveSpaceVariety
    P.ambientDimension
  let i : H.hilbert ⟶ A.toOver := Over.homMk P.embedding P.over_base
  let kA := k ≫ prod.map i (𝟙 X.toOver)
  let : IsImmersion k.left := hk
  let : IsClosedImmersion i.left := P.closedImmersion
  let : IsImmersion (prod.map i (𝟙 X.toOver)).left := overProdMap_isImmersion i inferInstance
  have hkA : IsImmersion kA.left := inferInstanceAs
    (IsImmersion (k.left ≫ (prod.map i (𝟙 X.toOver)).left))
  refine ⟨y, U, T, π, A, kA, F, hU, hT, hFinite, hEt, hkA, ?_, hZero, hInf⟩
  change (k ≫ prod.map i (𝟙 X.toOver)) ≫ prod.snd = _
  rw [Category.assoc, prod.map_snd, Category.comp_id, hp]

#print axioms exists_rationalCurve_through_genericPoint
#print axioms exists_finiteEtale_rationalCurveFamily

end
end Mumford.Betti
