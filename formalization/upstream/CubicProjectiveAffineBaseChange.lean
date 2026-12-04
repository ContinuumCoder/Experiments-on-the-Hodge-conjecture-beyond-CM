import MumfordUpstream.CubicProjectiveBaseLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Each affine coordinate chart of polynomial projective space
commutes with arbitrary base change of its coefficient ring. -/

namespace MumfordUpstream.CubicProjectiveBaseTransition

open AlgebraicGeometry CategoryTheory Limits Graded MvPolynomial HomogeneousLocalization
open CubicProjectiveBaseLocalization
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

private abbrev x (R : Type u) [CommRing R] (i : Fin 5) : MvPolynomial (Fin 5) R := X i
private abbrev hx (R : Type u) [CommRing R] (i : Fin 5) : x R i ∈ gradedCoordinates R 1 :=
  X_mem_homogeneousSubmodule_one R i

private theorem equivalentChartStructure (i : Fin 5) (t : MvPolynomial (Fin 5) R)
    (ht : t = x R i) (hd : t ∈ gradedCoordinates R 1) :
    Spec.map ((AwayCongr.awayCongr (𝒜 := gradedCoordinates R) ht).trans
      (chartRingEquiv R i)).toCommRingCatIso.hom ≫
        Proj.awayι (gradedCoordinates R) t hd one_pos ≫ projectiveStructure R =
      Spec.map (CommRingCat.ofHom (C : R →+* MvPolynomial {j : Fin 5 // j ≠ i} R)) := by
  subst t
  have hE : (AwayCongr.awayCongr (𝒜 := gradedCoordinates R) (rfl : x R i = x R i)).trans
      (chartRingEquiv R i) = chartRingEquiv R i := by
    ext a
    rfl
  rw [hE]
  unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change dehomogenizeAt R i
      (fromZeroRingHom (gradedCoordinates R) (Submonoid.powers (x R i))
        (algebraMap R (gradedCoordinates R 0) a)) = C a
  have h : fromZeroRingHom (gradedCoordinates R) (Submonoid.powers (x R i))
        (algebraMap R (gradedCoordinates R 0) a) = awayConst R i a := by
    apply val_injective
    rw [val_awayConst]
    rfl
  rw [h]
  change dehomogenizeAt R i (Away.mk _ _ 0 (C a) _) = _
  rw [dehomogenizeAt_mk, dehomogenizeAux_C]

private abbrev chartProjection (R : Type u) [CommRing R] (t : MvPolynomial (Fin 5) R)
    (ht : t ∈ gradedCoordinates R 1) :=
  Proj.awayι (gradedCoordinates R) t ht one_pos ≫ projectiveStructure R

/-- The actual affine open with a designated invertible projective
coordinate is Cartesian over an arbitrary change of base ring. -/
theorem coefficientProjectiveAffineChart_isPullback [Algebra R S] (i : Fin 5) :
    let f := algebraMap R S
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded f) (x R i))))
      (chartProjection S (coefficientGraded f (x R i)) ((coefficientGraded f).map_mem (hx R i)))
      (chartProjection R (x R i) (hx R i)) (Spec.map (CommRingCat.ofHom f)) := by
  let f := algebraMap R S
  let I := {j : Fin 5 // j ≠ i}
  let A := MvPolynomial I R
  let B := MvPolynomial I S
  let eR := Scheme.Spec.mapIso (chartRingEquiv R i).toCommRingCatIso.op
  let eS := Scheme.Spec.mapIso (imageChartEquiv f i).toCommRingCatIso.op
  have hf : IsPushout (CommRingCat.ofHom (C : R →+* A)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (MvPolynomial.map f : A →+* B)) (CommRingCat.ofHom (C : S →+* B)) :=
    CommRingCat.isPushout_of_isPushout R A S B
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ hf
  refine h.of_iso eS eR (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change Spec.map (CommRingCat.ofHom (MvPolynomial.map f : A →+* B)) ≫
      Spec.map (chartRingEquiv R i).toCommRingCatIso.hom =
        Spec.map (imageChartEquiv f i).toCommRingCatIso.hom ≫
          Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded f) (x R i)))
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) (awayMap_normalized f i).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (equivalentChartStructure i _ (coefficientGraded_X f i) _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    have hr : (AwayCongr.awayCongr (𝒜 := gradedCoordinates R) (rfl : x R i = x R i)).trans
        (chartRingEquiv R i) = chartRingEquiv R i := by ext z; rfl
    have hs := equivalentChartStructure i (x R i) rfl (hx R i)
    rw [hr] at hs
    exact hs.symm
  · simp [f]

#print axioms coefficientProjectiveAffineChart_isPullback

end

end MumfordUpstream.CubicProjectiveBaseTransition
