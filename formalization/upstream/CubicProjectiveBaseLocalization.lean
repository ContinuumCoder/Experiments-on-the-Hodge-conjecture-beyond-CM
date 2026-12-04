import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import MumfordUpstream.CubicProjectiveBaseTransition

/-! # The punctured-base overlap is open in polynomial projective space -/

namespace MumfordUpstream.CubicProjectiveBaseLocalization

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

/-- The coefficient image of a standard projective chart has the
ordinary dehomogenized polynomial coordinates over the new ring. -/
def imageChartEquiv (f : R →+* S) (i : Fin 5) :
    Away (gradedCoordinates S) (coefficientGraded f (X i)) ≃+*
      MvPolynomial {j : Fin 5 // j ≠ i} S :=
  (AwayCongr.awayCongr (𝒜 := gradedCoordinates S) (coefficientGraded_X f i)).trans
    (SpaceChart.MvPolynomial.chartRingEquiv S i)

theorem awayMap_normalized (f : R →+* S) (i : Fin 5) :
    ((imageChartEquiv f i).toRingHom).comp (Away.map (coefficientGraded f) (X i)) =
      (MvPolynomial.map f).comp (SpaceChart.MvPolynomial.chartRingEquiv R i).toRingHom := by
  ext z : 1
  let E := SpaceChart.MvPolynomial.chartRingEquiv R i
  obtain ⟨p, rfl⟩ := E.symm.surjective z
  change imageChartEquiv f i (Away.map (coefficientGraded f) (X i) (E.symm p)) = MvPolynomial.map f (E (E.symm p))
  rw [E.apply_symm_apply]
  have h := SpaceChart.MvPolynomial.homogenizeAt_map R f i p
  have hh := congrArg (SpaceChart.MvPolynomial.chartRingEquiv S i) h
  change (SpaceChart.MvPolynomial.chartRingEquiv S i)
      ((SpaceChart.MvPolynomial.chartRingEquiv S i).symm (MvPolynomial.map f p)) =
    imageChartEquiv f i (Away.map (coefficientGraded f) (X i) (E.symm p)) at hh
  exact hh.symm.trans ((SpaceChart.MvPolynomial.chartRingEquiv S i).apply_symm_apply _)

private theorem chartSpecMap_open (r : R) [Algebra R S] [IsLocalization.Away r S] (i : Fin 5) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded (algebraMap R S)) (X i)))) := by
  let f := algebraMap R S
  let I := {j : Fin 5 // j ≠ i}
  let E := SpaceChart.MvPolynomial.chartRingEquiv R i
  let D := imageChartEquiv f i
  have h : Away.map (coefficientGraded f) (X i) =
      D.symm.toRingHom.comp ((MvPolynomial.map f).comp E.toRingHom) := by
    ext z : 1
    apply D.injective
    exact (RingHom.congr_fun (awayMap_normalized f i) z).trans (D.apply_symm_apply _).symm
  have hp : (Submonoid.powers r).map (C (σ := I)) = Submonoid.powers (C (σ := I) r) :=
    Submonoid.map_powers C r
  let : IsLocalization.Away (C (σ := I) r) (MvPolynomial I S) := by
    change IsLocalization (Submonoid.powers (C (σ := I) r)) (MvPolynomial I S)
    rw [← hp]
    exact MvPolynomial.isLocalization (σ := I) (Submonoid.powers r) S
  have hP : IsOpenImmersion (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) f))) :=
    IsOpenImmersion.of_isLocalization (C (σ := I) r)
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) f))) := hP
  have hc : CommRingCat.ofHom (Away.map (coefficientGraded f) (X i)) =
      E.toCommRingCatIso.hom ≫ CommRingCat.ofHom (MvPolynomial.map f) ≫ D.toCommRingCatIso.inv := by
    exact congrArg CommRingCat.ofHom h
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded f) (X i))))
  rw [hc, Spec.map_comp, Spec.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem chartRestriction_open (r : R) [Algebra R S] [IsLocalization.Away r S] (i : Fin 5) :
    IsOpenImmersion ((coefficientProjectiveMap (algebraMap R S)) ∣_
      (MvPolynomialClosure.MvPolynomial.coordinateOpen (R := R) i)) := by
  let f := algebraMap R S
  let U := MvPolynomialClosure.MvPolynomial.coordinateOpen (R := R) i
  let V := Proj.basicOpen (gradedCoordinates S) (coefficientGraded f (X i))
  let g := coefficientProjectiveMap f
  let hR := SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R i
  let hS := (coefficientGraded f).map_mem hR
  let E := Proj.basicOpenIsoSpec (gradedCoordinates R) (X i) hR one_pos
  let D := Proj.basicOpenIsoSpec (gradedCoordinates S) (coefficientGraded f (X i)) hS one_pos
  let h := Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded f) (X i)))
  let : IsOpenImmersion h := chartSpecMap_open r i
  have hg : (g ∣_ U) = D.hom ≫ h ≫ E.inv := by
    apply (cancel_mono U.ι).mp
    apply (cancel_epi D.inv).mp
    have hProg : D.inv ≫ V.ι ≫ g = h ≫ E.inv ≫ U.ι := by
      change Proj.awayι (gradedCoordinates S) _ hS one_pos ≫ g =
        h ≫ Proj.awayι (gradedCoordinates R) (X i) hR one_pos
      unfold g coefficientProjectiveMap
      exact Proj.awayι_comp_map _ _ one_pos _ hR
    simp only [Category.assoc, morphismRestrict_ι, Iso.inv_hom_id_assoc]
    exact hProg
  change IsOpenImmersion (g ∣_ U)
  rw [hg]
  infer_instance

/-- Restricting the coefficient ring to a principal open gives an actual
open immersion of polynomial projective schemes. -/
theorem coefficientLocalization_openImmersion (r : R) [Algebra R S] [IsLocalization.Away r S] :
    IsOpenImmersion (coefficientProjectiveMap (algebraMap R S)) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsOpenImmersion)
    (MvPolynomialClosure.MvPolynomial.coordinateOpen (R := R) (σ := Fin 5))
    MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top ?_
  exact chartRestriction_open r

#print axioms coefficientLocalization_openImmersion

end

end MumfordUpstream.CubicProjectiveBaseLocalization
