import MumfordUpstream.ReesChartCoefficientSpecialization
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.QuotientBaseChange

/-! A coefficient specialization is cartesian on the actual Rees blowup once all powers have exact coefficient intersections. -/

namespace OAI.AlgebraicGeometry.Resolution.Blowups

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Blowup.Charts.Construction ChartLift.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

universe u

private theorem spec_surjectiveSquare_isPullback {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (c : A →+* C) (d : B →+* D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hComm : g.comp c = d.comp f) (hKer : RingHom.ker g = (RingHom.ker f).map c) :
    IsPullback (Spec.map (CommRingCat.ofHom d)) (Spec.map (CommRingCat.ofHom g))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom c)) := by
  let : Algebra A C := c.toAlgebra
  let I := RingHom.ker f
  let J := I.map c
  let : Algebra (A ⧸ I) (C ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap (show I ≤ J.comap (algebraMap A C) from Ideal.le_comap_map)
  let e₀ := RingHom.quotientKerEquivOfSurjective hf
  let e₁ : C ⧸ J ≃+* D := (Ideal.quotEquivOfEq hKer.symm).trans (RingHom.quotientKerEquivOfSurjective hg)
  have h₀ (x : A) : e₀ (Ideal.Quotient.mk I x) = f x := rfl
  have h₁ (x : C) : e₁ (Ideal.Quotient.mk J x) = g x := rfl
  let j := Scheme.Spec.mapIso e₀.symm.toCommRingCatIso.op
  let i := Scheme.Spec.mapIso e₁.symm.toCommRingCatIso.op
  have h := Affine.QuotientBaseChange.Construction.affineQuotient_baseChange_isPullback (S := C) I
  refine h.of_iso i j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) (C ⧸ J))) ≫ Spec.map e₀.symm.toCommRingCatIso.hom =
      Spec.map e₁.symm.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom d)
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    change algebraMap (A ⧸ I) (C ⧸ J) (e₀.symm (f x)) = e₁.symm (d (f x))
    rw [← h₀ x,e₀.symm_apply_apply,h₀]
    change Ideal.Quotient.mk J (c x) = e₁.symm (d (f x))
    apply e₁.injective
    rw [h₁,e₁.apply_symm_apply]
    exact RingHom.congr_fun hComm x
  · simp only [Iso.refl_hom,Category.comp_id]
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map e₁.symm.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom g)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk J x = e₁.symm (g x)
    rw [← h₁,e₁.symm_apply_apply]
  · simp only [Iso.refl_hom,Category.comp_id]
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map e₀.symm.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom f)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk I x = e₀.symm (f x)
    rw [← h₀,e₀.symm_apply_apply]
  · rfl

variable {A B : Type u} [CommRing A] [CommRing B]

private theorem blowupChart_specialization_isPullback (I : Ideal A) (f : A →+* B) (a : I)
    (hf : Function.Surjective f) (hP : ∀ n, RingHom.ker f ⊓ I^n = RingHom.ker f*I^n) :
    IsPullback (Spec.map (CommRingCat.ofHom (blowupChartMap I f a)))
      (Spec.map (CommRingCat.ofHom (blowupChartConstants (I.map f) ⟨f a.val,Ideal.mem_map_of_mem f a.property⟩)))
      (Spec.map (CommRingCat.ofHom (blowupChartConstants I a))) (Spec.map (CommRingCat.ofHom f)) := by
  exact (spec_surjectiveSquare_isPullback f (blowupChartMap I f a) (blowupChartConstants I a)
    (blowupChartConstants (I.map f) ⟨f a.val,Ideal.mem_map_of_mem f a.property⟩)
    hf (blowupChartMap_surjective_of_surjective I f a hf)
    (RingHom.ext (blowupChartMap_constants I f a))
    (blowupChartMap_ker_of_power_intersection I f a hP)).flip

/-- The specialization of the actual blowup is the blowup of the
specialized center under the exactness condition on its powers. -/
theorem affineBlowup_coefficient_specialization_isPullback (I : Ideal A) (f : A →+* B)
    (hf : Function.Surjective f) (hP : ∀ n, RingHom.ker f ⊓ I^n = RingHom.ker f*I^n) :
    IsPullback (ReesMap.Construction.affineBlowupMap I f)
      (ReesGrading.Construction.affineBlowupToSpec (I.map f)) (ReesGrading.Construction.affineBlowupToSpec I)
      (Spec.map (CommRingCat.ofHom f)) := by
  let 𝒰 := (Blowup.Cover.Construction.affineBlowupAffineCover I).openCover
  apply Scheme.isPullback_of_openCover _ _ _ _ 𝒰
  intro a
  change I at a
  let b : I.map f := ⟨f a.val,Ideal.mem_map_of_mem f a.property⟩
  let jA := Proj.awayι (ReesGrading.Construction.reesGrade I) (reesGenerator I a) (reesGenerator_mem I a) (by decide)
  let jB := Proj.awayι (ReesGrading.Construction.reesGrade (I.map f)) (reesGenerator (I.map f) b)
    (reesGenerator_mem (I.map f) b) (by decide)
  let c := Spec.map (CommRingCat.ofHom (blowupChartMap I f a))
  have hChart : IsPullback c jB jA (ReesMap.Construction.affineBlowupMap I f) :=
    Blowup.FlatBaseChange.Construction.affineBlowupMap_chart_isPullback I f a
  have hOuter : IsPullback c (jB ≫ ReesGrading.Construction.affineBlowupToSpec (I.map f))
      (jA ≫ ReesGrading.Construction.affineBlowupToSpec I) (Spec.map (CommRingCat.ofHom f)) := by
    dsimp only [jA,jB,c]
    rw [affineBlowup_chart_structureMap,affineBlowup_chart_structureMap]
    exact blowupChart_specialization_isPullback I f a hf hP
  change IsPullback (pullback.snd (ReesMap.Construction.affineBlowupMap I f) jA)
    (pullback.fst (ReesMap.Construction.affineBlowupMap I f) jA ≫ ReesGrading.Construction.affineBlowupToSpec (I.map f))
    (jA ≫ ReesGrading.Construction.affineBlowupToSpec I) (Spec.map (CommRingCat.ofHom f))
  apply hOuter.of_iso hChart.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
    exact hChart.flip.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom,Category.comp_id]
    exact (hChart.flip.isoPullback_hom_fst_assoc _).symm
  · simp
  · simp

#print axioms affineBlowup_coefficient_specialization_isPullback

end
end OAI.AlgebraicGeometry.Resolution.Blowups
