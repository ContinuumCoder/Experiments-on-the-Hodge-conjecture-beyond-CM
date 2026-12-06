import MumfordUpstream.CubicRelativeAffineCoordinates
import MumfordUpstream.CubicRelativeProjectiveCharts

/-! The finite affine open used for the modification is the dehomogenized finite projective chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition CubicProjectiveBaseLocalization
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.SheafCohomology.Projective SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev k := (0 : Fin 5)
private abbrev x (A : Type) [CommRing A] : MvPolynomial (Fin 5) A := X k
private abbrev hX (A : Type) [CommRing A] : x A ∈ gradedCoordinates A 1 := X_mem_homogeneousSubmodule_one A k

private def pivotChart (A : Type) [CommRing A] :
    Spec (CommRingCat.of (MvPolynomial WitnessFibreIndex A)) ⟶ Proj (gradedCoordinates A) :=
  Spec.map (chartRingEquiv A k).toCommRingCatIso.hom ≫ Proj.awayι (gradedCoordinates A) (x A) (hX A) one_pos

private theorem pivotWithEq (A : Type) [CommRing A] (z : MvPolynomial (Fin 5) A) (h : z = x A)
    (hz : z ∈ gradedCoordinates A 1) :
    Spec.map ((AwayCongr.awayCongr (𝒜 := gradedCoordinates A) h).trans (chartRingEquiv A k)).toCommRingCatIso.hom ≫
      Proj.awayι (gradedCoordinates A) z hz one_pos = pivotChart A := by
  subst z
  have he : (AwayCongr.awayCongr (𝒜 := gradedCoordinates A) (rfl : x A = x A)).trans (chartRingEquiv A k) =
      chartRingEquiv A k := by ext z; rfl
  rw [he]
  rfl

private theorem pivotChart_natural {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    pivotChart B ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := WitnessFibreIndex) f)) ≫ pivotChart A := by
  let g := coefficientGraded f
  let t := g (x A)
  let hT : t ∈ gradedCoordinates B 1 := g.map_mem (hX A)
  let E := imageChartEquiv f k
  have hi : Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι (gradedCoordinates B) t hT one_pos = pivotChart B :=
    pivotWithEq B t (coefficientGraded_X f k) hT
  have he : Proj.awayι (gradedCoordinates B) t hT one_pos ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (Away.map g (x A))) ≫ Proj.awayι (gradedCoordinates A) (x A) (hX A) one_pos :=
    Proj.awayι_comp_map g (coefficientGraded_irrelevant_le f) one_pos (x A) (hX A)
  rw [← hi,Category.assoc,he]
  unfold pivotChart
  simp only [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ Proj.awayι (gradedCoordinates A) (x A) (hX A) one_pos)
    (awayMap_normalized f k)

private theorem pivotChart_over (A : Type) [CommRing A] :
    pivotChart A ≫ projectiveStructure A = Spec.map (CommRingCat.ofHom (C : A →+* MvPolynomial WitnessFibreIndex A)) := by
  let j := Proj.awayι (gradedCoordinates A) (x A) (hX A) one_pos
  let e := (chartRingEquiv A k).toCommRingCatIso
  change (Spec.map e.hom ≫ j) ≫ projectiveStructure A = _
  unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  simp only [← Category.assoc]
  rw [Category.assoc (Spec.map e.hom) j,Proj.awayι_toSpecZero]
  simp only [← Category.assoc,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change chartRingEquiv A k (fromZeroRingHom (gradedCoordinates A) (Submonoid.powers (x A))
    (algebraMap A (gradedCoordinates A 0) y)) = C y
  change dehomogenizeAt A k (fromZeroRingHom (gradedCoordinates A) (Submonoid.powers (x A))
    (algebraMap A (gradedCoordinates A 0) y)) = C y
  rw [show fromZeroRingHom (gradedCoordinates A) (Submonoid.powers (x A))
      (algebraMap A (gradedCoordinates A 0) y) = Away.mk (gradedCoordinates A) (hX A) 0 (C y)
        (isHomogeneous_C (Fin 5) y) from rfl,dehomogenizeAt_mk,dehomogenizeAux_C]

def relativeFiniteAffineToChart (R : Type) [CommRing R] :
    Spec (CommRingCat.of (RelativeNewtonCoordinates R)) ⟶ relativeBaseChart R :=
  Spec.map (relativeAffinePolynomialEquiv R).toRingEquiv.toCommRingCatIso.inv ≫ pivotChart (Polynomial R)

theorem relativeFiniteAffineToChart_factor (R : Type) [CommRing R] :
    relativeFiniteAffineToChart R = Spec.map (relativeAffinePolynomialEquiv R).toRingEquiv.toCommRingCatIso.inv ≫
      Spec.map (chartRingEquiv (Polynomial R) k).toCommRingCatIso.hom ≫
        Proj.awayι (gradedCoordinates (Polynomial R)) (x (Polynomial R)) (hX (Polynomial R)) one_pos := rfl

instance (R : Type) [CommRing R] : IsOpenImmersion (relativeFiniteAffineToChart R) := by
  unfold relativeFiniteAffineToChart pivotChart
  infer_instance

private theorem relativeFiniteAffineToChart_over (R : Type) [CommRing R] [Algebra ℂ R] :
    relativeFiniteAffineToChart R ≫ relativeChartToBase R =
      Spec.map (CommRingCat.ofHom (C : R →+* RelativeNewtonCoordinates R)) := by
  let E := relativeAffinePolynomialEquiv R
  unfold relativeFiniteAffineToChart relativeChartToBase
  rw [Category.assoc,← Category.assoc (pivotChart (Polynomial R)),pivotChart_over]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change E.symm (C (Polynomial.C y)) = C y
  exact E.symm_apply_eq.mpr (relativeAffinePolynomialEquiv_constant R y).symm

private theorem relativeFiniteAffineToChart_natural (R : Type) [CommRing R] [Algebra ℂ R] :
    relativeFiniteAffineToChart R ≫ relativeChartToOriginalChart R =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 5) (algebraMap ℂ R))) ≫ relativeFiniteAffineToChart ℂ := by
  let f := algebraMap ℂ R
  let e₀ := relativeAffinePolynomialEquiv ℂ
  let e₁ := relativeAffinePolynomialEquiv R
  unfold relativeFiniteAffineToChart relativeChartToOriginalChart
  rw [Category.assoc,pivotChart_natural]
  simp only [← Category.assoc,← Spec.map_comp]
  apply congrArg (· ≫ pivotChart (Polynomial ℂ))
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro F
  change e₁.symm ((MvPolynomial.map (Polynomial.mapRingHom f)) F) = MvPolynomial.map f (e₀.symm F)
  apply e₁.injective
  have h := DFunLike.congr_fun (relativeAffinePolynomialEquiv_natural f) (e₀.symm F)
  change e₁ (MvPolynomial.map f (e₀.symm F)) = MvPolynomial.map (Polynomial.mapRingHom f) (e₀ (e₀.symm F)) at h
  rw [e₁.apply_symm_apply]
  rw [e₀.apply_symm_apply] at h
  exact h.symm

/-- The chart used to form the proper modification is the explicit affine
open of the relative homogeneous model. -/
theorem cubicRelativeFiniteAffineEmbedding_viaProjective (R : Type) [CommRing R] [Algebra ℂ R] :
    relativeFiniteAffineToChart R ≫ cubicRelativeChartEmbedding R false = cubicRelativeFiniteAffineEmbedding R := by
  apply pullback.hom_ext
  · rw [Category.assoc,(cubicRelativeChartEmbedding_isPullback R false).w.symm,← Category.assoc,
      relativeFiniteAffineToChart_natural,Category.assoc]
    exact (cubicRelativeFiniteAffineEmbedding_isPullback R).w
  · change (relativeFiniteAffineToChart R ≫ cubicRelativeChartEmbedding R false) ≫ cubicRelativeAmbientProjection R = _
    rw [Category.assoc,cubicRelativeChartEmbedding_over,relativeFiniteAffineToChart_over]
    exact (cubicRelativeFiniteAffineEmbedding_over R).symm

#print axioms cubicRelativeFiniteAffineEmbedding_viaProjective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
