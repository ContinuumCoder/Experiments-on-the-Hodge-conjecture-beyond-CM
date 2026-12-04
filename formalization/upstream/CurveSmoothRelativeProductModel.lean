import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import MumfordUpstream.NativeProjectiveProductCycles

/-! A projective model for the relative product of a compact covering
curve with the total space of a projective family. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti Mumford.GeometricCorrespondences
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open scoped MonoidalCategory

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Vty := Mumford.Betti.Variety

variable {S : CS} {E X : Vty} (a : E.toOver ⟶ S) (b : X.toOver ⟶ S)

/-- The actual fibre product of the compact cover and the compact family. -/
def relativeProduct : CS := Over.mk (pullback.snd a.left b.left ≫ X.toOver.hom)

def relativeSecond : relativeProduct a b ⟶ X.toOver := Over.homMk (pullback.snd a.left b.left) rfl

def relativeFirst : relativeProduct a b ⟶ E.toOver :=
  Over.homMk (pullback.fst a.left b.left) (by
    change pullback.fst a.left b.left ≫ E.toOver.hom = pullback.snd a.left b.left ≫ X.toOver.hom
    rw [← a.w, ← b.w, ← Category.assoc, ← Category.assoc, pullback.condition])

theorem relative_over : relativeFirst a b ≫ a = relativeSecond a b ≫ b :=
  Over.OverMorphism.ext pullback.condition

/-- The actual closed fibre-product locus in the native Segre product. -/
def relativeInclusion : relativeProduct a b ⟶ (nativeProduct E X).toOver :=
  (nativeProductLimit E X).lift (BinaryFan.mk (relativeFirst a b) (relativeSecond a b))

@[reassoc] theorem relativeInclusion_fst :
    relativeInclusion a b ≫ nativeProductFst E X = relativeFirst a b :=
  (nativeProductLimit E X).fac _ ⟨WalkingPair.left⟩

@[reassoc] theorem relativeInclusion_snd :
    relativeInclusion a b ≫ nativeProductSnd E X = relativeSecond a b :=
  (nativeProductLimit E X).fac _ ⟨WalkingPair.right⟩

instance relativeInclusion_isClosedImmersion [IsSeparated S.hom] :
    IsClosedImmersion (relativeInclusion a b).left := by
  let e := pullback.congrHom a.w b.w
  let m : (relativeProduct a b).left ⟶ (nativeProduct E X).toOver.left :=
    pullback.mapDesc a.left b.left S.hom ≫ e.hom
  have hm : (relativeInclusion a b).left = m := by
    apply pullback.hom_ext
    · have H := congrArg (fun k => k.left) (relativeInclusion_fst a b)
      change (relativeInclusion a b).left ≫ pullback.fst E.toOver.hom X.toOver.hom =
        pullback.fst a.left b.left at H
      simpa [m, e, pullback.mapDesc] using H
    · have H := congrArg (fun k => k.left) (relativeInclusion_snd a b)
      change (relativeInclusion a b).left ≫ pullback.snd E.toOver.hom X.toOver.hom =
        pullback.snd a.left b.left at H
      simpa [m, e, pullback.mapDesc] using H
  rw [hm]
  dsimp only [m]
  infer_instance

variable [IsSeparated S.hom] (V : X.toOver.left.Opens)

/-- Restrict the compact relative product above the chosen open of the
family. Compactification preserves this entire literal open. -/
abbrev relativeProductOpen : CS :=
  openSchemeOver (relativeProduct a b) ((relativeSecond a b).left ⁻¹ᵁ V)

abbrev relativeProductOpenInclusion : relativeProductOpen a b V ⟶ relativeProduct a b :=
  openSchemeInclusion (relativeProduct a b) ((relativeSecond a b).left ⁻¹ᵁ V)

abbrev relativeProductOpenSecond : relativeProductOpen a b V ⟶ openSchemeOver X.toOver V :=
  restrictedSchemeMap (relativeSecond a b) V

/-- Resolve the closure of the actual smooth relative product open, with
an exact pullback square over the target family open. -/
theorem exists_smoothRelativeProductModel [IsIntegral (relativeProductOpen a b V).left]
    [Smooth (relativeProductOpen a b V).hom]
    [IsProper a.left] [IsProper b.left] :
    ∃ (R : Vty) (F : R.toOver ⟶ (nativeProduct E X).toOver)
      (j : relativeProductOpen a b V ⟶ R.toOver),
      IsProper F.left ∧ IsOpenImmersion j.left ∧
      j ≫ F = relativeProductOpenInclusion a b V ≫ relativeInclusion a b ∧
      (F ≫ nativeProductFst E X) ≫ a = (F ≫ nativeProductSnd E X) ≫ b ∧
      IsPullback (relativeProductOpenSecond a b V).left j.left V.ι
        (F ≫ nativeProductSnd E X).left := by
  let T := relativeProduct a b
  let A := (nativeProduct E X).presentation.projective
  let i := relativeInclusion a b
  let u := relativeProductOpenInclusion a b V
  let P : Foundations.Scheme.SmoothProjective.ProjectivePresentation T.left T.hom :=
    ⟨A.ambientDimension, i.left ≫ A.embedding, by
      let : IsClosedImmersion A.embedding := A.closedImmersion
      infer_instance, by
      rw [Category.assoc, A.over_base]
      exact i.w⟩
  let : IsNoetherian T.left := P.isNoetherian
  let : NoetherianSpace (relativeProductOpen a b V).left := by
    change NoetherianSpace (↥((relativeSecond a b).left ⁻¹ᵁ V : Set T.left))
    infer_instance
  let : QuasiCompact u.left := inferInstance
  let : IsImmersion u.left := inferInstance
  obtain ⟨R, r, j, hr, hj, hjr, hPB⟩ := resolveImagePreservingSource u P
  let : IsProper r.left := hr
  refine ⟨R, r ≫ i, j, ?_, hj, ?_, ?_, ?_⟩
  · change IsProper (r.left ≫ i.left)
    infer_instance
  · rw [← Category.assoc, hjr]
  · change ((r ≫ i) ≫ nativeProductFst E X) ≫ a = ((r ≫ i) ≫ nativeProductSnd E X) ≫ b
    simp only [Category.assoc, i, relativeInclusion_fst_assoc, relativeInclusion_snd_assoc, relative_over]
  · have hx := (isPullback_morphismRestrict (relativeSecond a b).left V).flip
    have hy := hPB.flip.paste_vert hx
    have hz : (r ≫ i ≫ nativeProductSnd E X).left = r.left ≫ (relativeSecond a b).left :=
      congrArg (fun v => v.left) (congrArg (fun v => r ≫ v) (relativeInclusion_snd a b))
    change IsPullback ((relativeSecond a b).left ∣_ V) j.left V.ι
      ((r ≫ i) ≫ nativeProductSnd E X).left
    rw [Category.assoc, hz]
    simpa only [Category.id_comp] using hy.flip

#print axioms relativeInclusion_isClosedImmersion
#print axioms exists_smoothRelativeProductModel

end
end MumfordUpstream.CurveSmoothRelativeProductModel
