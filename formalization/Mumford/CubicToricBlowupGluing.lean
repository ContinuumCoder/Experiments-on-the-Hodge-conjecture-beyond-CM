import Mumford.CubicToricBlowupOverlapIso
import Mumford.CubicToricSchemeOverlap

/-! The affine identifications glue to an isomorphism between the
Newton scheme and the blowup of its monomial center. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u

abbrev ampleNewtonChart (a : Fin 29) := newtonFaceScheme.obj (maximalFace a)

abbrev ampleNativeChart (a : Fin 29) := Spec (CommRingCat.of (AmpleBlowupChart a))

def ampleSchemeChartIso (a : Fin 29) : ampleNewtonChart a ≅ ampleNativeChart a :=
  Scheme.Spec.mapIso (ampleBlowupChartIso a).toCommRingCatIso.op

private abbrev sourceCover := witnessNewtonMaximalCover

private abbrev targetCover := ampleBlowupVertexCover.openCover

private abbrev sourceOverlap (a b : Fin 29) := NewtonOverlap (maximalFace a) (maximalFace b)

private abbrev targetOverlap (a b : Fin 29) := pullback (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b)

private def ampleSpecOverlapIso (a b : Fin 29) :
    newtonFaceScheme.obj (ampleCommonFace a b) ≅ Spec (CommRingCat.of (AmpleBlowupOverlap a b)) :=
  Scheme.Spec.mapIso (ampleBlowupOverlapIso a b).toCommRingCatIso.op

private def nativeOverlapIso (a b : Fin 29) :
    targetOverlap a b ≅ Spec (CommRingCat.of (AmpleBlowupOverlap a b)) :=
  Blowup.OverlapGlobalIntersection.Construction.blowupChartOverlapPullbackIso
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)

private theorem specRingMap_comp_eq {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (g : R →+* S) (f : S →+* U) (i : R →+* T) (j : T →+* U)
    (h : f.comp g = j.comp i) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

private theorem ampleSchemeChartIso_hom (a : Fin 29) :
    (ampleSchemeChartIso a).hom = Spec.map (CommRingCat.ofHom (ampleBlowupChartLift a)) := rfl

private theorem ampleSpecOverlapIso_hom (a b : Fin 29) :
    (ampleSpecOverlapIso a b).hom = Spec.map (CommRingCat.ofHom (ampleBlowupOverlapIso a b).toRingHom) := rfl

private theorem newtonFaceScheme_map_explicit {S T : NewtonFace} (h : S ≤ T) :
    newtonFaceScheme.map (homOfLE h) = Spec.map (CommRingCat.ofHom (rayRingRestriction h)) := rfl

private theorem ampleSpecOverlapIso_left (a b : Fin 29) :
    (ampleSpecOverlapIso a b).hom ≫ Spec.map (CommRingCat.ofHom (ampleNativeOverlapLeft a b)) =
      newtonFaceScheme.map (homOfLE (faceInter_le_left (maximalFace a) (maximalFace b))) ≫
        (ampleSchemeChartIso a).hom := by
  rw [ampleSpecOverlapIso_hom,ampleSchemeChartIso_hom,newtonFaceScheme_map_explicit]
  exact specRingMap_comp_eq _ _ _ _ (ampleBlowupOverlapIso_left a b)

private theorem ampleSpecOverlapIso_right (a b : Fin 29) :
    (ampleSpecOverlapIso a b).hom ≫ Spec.map (CommRingCat.ofHom (ampleNativeOverlapRight a b)) =
      newtonFaceScheme.map (homOfLE (faceInter_le_right (maximalFace a) (maximalFace b))) ≫
        (ampleSchemeChartIso b).hom := by
  rw [ampleSpecOverlapIso_hom,ampleSchemeChartIso_hom,newtonFaceScheme_map_explicit]
  exact specRingMap_comp_eq _ _ _ _ (ampleBlowupOverlapIso_right a b)

private def comparisonOverlapIso (a b : Fin 29) : sourceOverlap a b ≅ targetOverlap a b :=
  (witnessNewtonOverlapIso (maximalFace a) (maximalFace b)).symm ≪≫
    ampleSpecOverlapIso a b ≪≫ (nativeOverlapIso a b).symm

private theorem comparisonOverlap_left (a b : Fin 29) :
    (comparisonOverlapIso a b).hom ≫ pullback.fst (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b) =
      pullback.fst (sourceCover.f a) (sourceCover.f b) ≫ (ampleSchemeChartIso a).hom := by
  have h := Blowup.OverlapGlobalIntersection.Construction.blowupChartOverlapPullbackIso_left
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)
  change (nativeOverlapIso a b).hom ≫ Spec.map (CommRingCat.ofHom (ampleNativeOverlapLeft a b)) =
    pullback.fst (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b) at h
  rw [comparisonOverlapIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← h, Iso.inv_hom_id_assoc, ampleSpecOverlapIso_left, ← Category.assoc,
    ← witnessNewtonOverlapIso_left, Iso.inv_hom_id_assoc]
  rfl

private theorem comparisonOverlap_right (a b : Fin 29) :
    (comparisonOverlapIso a b).hom ≫ pullback.snd (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b) =
      pullback.snd (sourceCover.f a) (sourceCover.f b) ≫ (ampleSchemeChartIso b).hom := by
  have h := Blowup.OverlapGlobalIntersection.Construction.blowupChartOverlapPullbackIso_right
    ampleMonomialIdeal (ampleVertexGenerator a) (ampleVertexGenerator b)
  change (nativeOverlapIso a b).hom ≫ Spec.map (CommRingCat.ofHom (ampleNativeOverlapRight a b)) =
    pullback.snd (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b) at h
  rw [comparisonOverlapIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← h, Iso.inv_hom_id_assoc, ampleSpecOverlapIso_right, ← Category.assoc,
    ← witnessNewtonOverlapIso_right, Iso.inv_hom_id_assoc]
  rfl

private theorem ampleNewtonGluing (a b : Fin 29) :
    pullback.fst (sourceCover.f a) (sourceCover.f b) ≫
        ((ampleSchemeChartIso a).hom ≫ ampleBlowupVertexOpen a) =
      pullback.snd (sourceCover.f a) (sourceCover.f b) ≫
        ((ampleSchemeChartIso b).hom ≫ ampleBlowupVertexOpen b) := by
  rw [← Category.assoc, ← Category.assoc, ← comparisonOverlap_left, ← comparisonOverlap_right,
    Category.assoc, Category.assoc, pullback.condition]

def witnessNewtonToBlowup : witnessNewtonScheme ⟶ AmpleBlowupScheme :=
  sourceCover.glueMorphisms (fun a => (ampleSchemeChartIso a).hom ≫ ampleBlowupVertexOpen a)
    ampleNewtonGluing

@[reassoc]
theorem witnessNewtonToBlowup_chart (a : Fin 29) :
    sourceCover.f a ≫ witnessNewtonToBlowup =
      (ampleSchemeChartIso a).hom ≫ ampleBlowupVertexOpen a :=
  sourceCover.ι_glueMorphisms _ _ a

private theorem ampleBlowupGluing (a b : Fin 29) :
    pullback.fst (targetCover.f a) (targetCover.f b) ≫
        ((ampleSchemeChartIso a).inv ≫ sourceCover.f a) =
      pullback.snd (targetCover.f a) (targetCover.f b) ≫
        ((ampleSchemeChartIso b).inv ≫ sourceCover.f b) := by
  apply (cancel_epi (comparisonOverlapIso a b).hom).mp
  simp only [← Category.assoc]
  change (((comparisonOverlapIso a b).hom ≫
    pullback.fst (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b)) ≫ _) ≫ _ =
      (((comparisonOverlapIso a b).hom ≫
    pullback.snd (ampleBlowupVertexOpen a) (ampleBlowupVertexOpen b)) ≫ _) ≫ _
  rw [comparisonOverlap_left, comparisonOverlap_right]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  exact pullback.condition

def blowupToWitnessNewton : AmpleBlowupScheme ⟶ witnessNewtonScheme :=
  targetCover.glueMorphisms (fun a => (ampleSchemeChartIso a).inv ≫ sourceCover.f a)
    ampleBlowupGluing

@[reassoc]
theorem blowupToWitnessNewton_chart (a : Fin 29) :
    ampleBlowupVertexOpen a ≫ blowupToWitnessNewton =
      (ampleSchemeChartIso a).inv ≫ sourceCover.f a :=
  targetCover.ι_glueMorphisms _ _ a

def witnessNewtonBlowupIso : witnessNewtonScheme ≅ AmpleBlowupScheme where
  hom := witnessNewtonToBlowup
  inv := blowupToWitnessNewton
  hom_inv_id := by
    apply sourceCover.hom_ext
    intro a
    change Fin 29 at a
    rw [witnessNewtonToBlowup_chart_assoc, blowupToWitnessNewton_chart,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply targetCover.hom_ext
    intro a
    change Fin 29 at a
    change ampleBlowupVertexOpen a ≫ _ = _
    rw [blowupToWitnessNewton_chart_assoc, witnessNewtonToBlowup_chart,
      Iso.inv_hom_id_assoc, Category.comp_id]
    rfl

#print axioms witnessNewtonBlowupIso

end
end Mumford.Cubic.Toric
