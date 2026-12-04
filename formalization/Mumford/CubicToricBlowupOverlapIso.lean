import Mumford.CubicToricBlowupOverlapLocalization
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.OverlapGlobalIntersection

/-! The vertex charts identify the native blowup overlaps with the
same affine face in both Newton charts. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev AmpleBlowupOverlap (a b : Fin 29) :=
  Blowup.ChartOverlap.Construction.blowupChartOverlap
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)

abbrev ampleNativeRatio (a b : Fin 29) :=
  ExceptionalIdeal.Construction.blowupChartRatio
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)

abbrev ampleNativeOverlapLeft (a b : Fin 29) :
    AmpleBlowupChart a →+* AmpleBlowupOverlap a b :=
  Blowup.ChartOverlap.Construction.blowupChartOverlapLeft
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)

abbrev ampleNativeOverlapRight (a b : Fin 29) :
    AmpleBlowupChart b →+* AmpleBlowupOverlap a b :=
  Blowup.ChartOverlap.Construction.blowupChartOverlapRight
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)

def ampleFaceFromBlowupChartLeft (a b : Fin 29) :
    AmpleBlowupChart a →+* NewtonFaceRing (ampleCommonFace a b) :=
  (rayRingRestriction (faceInter_le_left (maximalFace a) (maximalFace b))).comp (ampleBlowupChartLift a)

def ampleFaceFromBlowupChartRight (a b : Fin 29) :
    AmpleBlowupChart b →+* NewtonFaceRing (ampleCommonFace a b) :=
  (rayRingRestriction (faceInter_le_right (maximalFace a) (maximalFace b))).comp (ampleBlowupChartLift b)

private theorem ampleChartLift_nativeRatio (a b : Fin 29) :
    ampleBlowupChartLift a (ampleNativeRatio a b) = ampleRatioElement a (Sum.inl b) :=
  ampleBlowupChartLift_ratios a (Sum.inl b)

private theorem awayLocalizationTransport {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S) (m : R) (t : S →+* T)
    (hLocalization : letI := t.toAlgebra; IsLocalization.Away (e m) T) :
    letI := (t.comp e.toRingHom).toAlgebra
    IsLocalization.Away m T := by
  letI := t.toAlgebra
  letI : IsLocalization.Away (e m) T := hLocalization
  letI := (t.comp e.toRingHom).toAlgebra
  have hMap (x : R) : algebraMap R T x = t (e x) := rfl
  apply IsLocalization.Away.mk
  · rw [hMap]
    exact IsLocalization.Away.algebraMap_isUnit (e m)
  · intro y
    obtain ⟨n,u,hu⟩ := IsLocalization.Away.surj (e m) y
    refine ⟨n,e.symm u,?_⟩
    rw [hMap,hMap,e.apply_symm_apply]
    exact hu
  · intro x y he
    have ht : t (e x) = t (e y) := by rwa [hMap,hMap] at he
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (e m) ht
    refine ⟨n,e.injective ?_⟩
    rw [map_mul,map_mul,map_pow]
    exact hn

theorem ampleFaceFromBlowupChartLeft_away (a b : Fin 29) :
    letI := (ampleFaceFromBlowupChartLeft a b).toAlgebra
    IsLocalization.Away (ampleNativeRatio a b) (NewtonFaceRing (ampleCommonFace a b)) := by
  let t : AmpleChartRing a →+* NewtonFaceRing (ampleCommonFace a b) :=
    rayRingRestriction (faceInter_le_left (maximalFace a) (maximalFace b))
  letI : Algebra (AmpleChartRing a) (NewtonFaceRing (ampleCommonFace a b)) := t.toAlgebra
  have h : IsLocalization.Away (ampleRatioElement a (Sum.inl b)) (NewtonFaceRing (ampleCommonFace a b)) :=
    ampleCommonFace_awayRatio a b
  have hr : ampleBlowupChartIso a (ampleNativeRatio a b) = ampleRatioElement a (Sum.inl b) :=
    ampleChartLift_nativeRatio a b
  exact awayLocalizationTransport (ampleBlowupChartIso a) (ampleNativeRatio a b) t (hr ▸ h)

def ampleBlowupOverlapIso (a b : Fin 29) :
    AmpleBlowupOverlap a b ≃+* NewtonFaceRing (ampleCommonFace a b) :=
  letI := (ampleNativeOverlapLeft a b).toAlgebra
  letI := (ampleFaceFromBlowupChartLeft a b).toAlgebra
  letI := Blowup.ChartOverlap.Construction.blowupChartOverlapLeft_isLocalization
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)
  letI := ampleFaceFromBlowupChartLeft_away a b
  (IsLocalization.algEquiv (Submonoid.powers (ampleNativeRatio a b))
    (AmpleBlowupOverlap a b) (NewtonFaceRing (ampleCommonFace a b))).toRingEquiv

theorem ampleBlowupOverlapIso_left (a b : Fin 29) :
    (ampleBlowupOverlapIso a b).toRingHom.comp (ampleNativeOverlapLeft a b) =
      ampleFaceFromBlowupChartLeft a b := by
  letI := (ampleNativeOverlapLeft a b).toAlgebra
  letI := (ampleFaceFromBlowupChartLeft a b).toAlgebra
  letI := Blowup.ChartOverlap.Construction.blowupChartOverlapLeft_isLocalization
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)
  letI := ampleFaceFromBlowupChartLeft_away a b
  apply RingHom.ext
  intro x
  change ampleBlowupOverlapIso a b (ampleNativeOverlapLeft a b x) =
    ampleFaceFromBlowupChartLeft a b x
  exact (IsLocalization.algEquiv (Submonoid.powers (ampleNativeRatio a b))
    (AmpleBlowupOverlap a b) (NewtonFaceRing (ampleCommonFace a b))).commutes x

private theorem ampleVertexInFace_regular (S : NewtonFace) (b : Fin 29) :
    IsRegular (ambientRingToFace S (ampleVertexGenerator b).val) := by
  let F := rayRingToLaurent S
  have hUnit : IsUnit (F (ambientRingToFace S (ampleVertexGenerator b).val)) :=
    DFunLike.congr_fun (ambientToLaurent_factor S) (ampleVertexGenerator b).val ▸
      ampleVertexToLaurent_isUnit b
  have hf := rayRingToLaurent_injective S
  exact ⟨fun x y h => hf (hUnit.isRegular.left (by simpa only [map_mul] using congrArg F h)),
    fun x y h => hf (hUnit.isRegular.right (by simpa only [map_mul] using congrArg F h))⟩

theorem ampleBlowupOverlapIso_right (a b : Fin 29) :
    (ampleBlowupOverlapIso a b).toRingHom.comp (ampleNativeOverlapRight a b) =
      ampleFaceFromBlowupChartRight a b := by
  let S := ampleCommonFace a b
  let f : AmpleBlowupOverlap a b →+* NewtonFaceRing S := (ampleBlowupOverlapIso a b).toRingHom
  let C (i : Fin 29) : NewtonAmbientRing →+* AmpleBlowupChart i :=
    Blowup.Charts.Construction.blowupChartConstants ampleMonomialIdeal (ampleVertexGenerator i)
  apply ChartLift.Construction.blowupChart_hom_ext ampleMonomialIdeal (ampleVertexGenerator b)
    (ambientRingToFace S) (ampleVertexInFace_regular S b)
  · intro x
    change f (ampleNativeOverlapRight a b (C b x)) =
      ambientRingToFace S x
    dsimp only [C]
    rw [Blowup.ChartOverlap.Construction.blowupChartOverlapRight_constants,
      ← Blowup.ChartOverlap.Construction.blowupChartOverlapLeft_constants]
    change (f.comp (ampleNativeOverlapLeft a b)) (C a x) = _
    rw [ampleBlowupOverlapIso_left]
    change rayRingRestriction _ (ampleBlowupChartLift a (C a x)) = _
    rw [ampleBlowupChartLift_constants]
    exact DFunLike.congr_fun (ambientRingToFace_restrict (faceInter_le_left (maximalFace a) (maximalFace b))) x
  · intro x
    change rayRingRestriction _ (ampleBlowupChartLift b (C b x)) = _
    rw [ampleBlowupChartLift_constants]
    exact DFunLike.congr_fun (ambientRingToFace_restrict (faceInter_le_right (maximalFace a) (maximalFace b))) x

#print axioms ampleBlowupOverlapIso_left
#print axioms ampleBlowupOverlapIso_right

end
end Mumford.Cubic.Toric
