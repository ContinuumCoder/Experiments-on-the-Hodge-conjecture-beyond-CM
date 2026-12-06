import MumfordUpstream.CubicRelativeClosedDivisor
import MumfordUpstream.CubicComplexAmbientFibre
import MumfordUpstream.CubicProjectivePointDiagonal
import MumfordUpstream.ProjectiveCubicCoefficientKernel
import MumfordUpstream.CubicAlgebraicDivisorGlobal
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The fibre of the compact relative divisor is the original compact cubic scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicEquations CubicAlgebraicFormsModel
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap CubicProjectiveBaseTransition
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev pointSpec (f : R →ₐ[ℂ] ℂ) := Spec.map (CommRingCat.ofHom f.toRingHom)

private theorem comap_ker_of_isPullback {Y Z X W : Scheme.{0}}
    (f : Y ⟶ X) (a : Z ⟶ X) [IsClosedImmersion f] (i : W ⟶ Z) (j : W ⟶ Y)
    (h : IsPullback i j a f) : f.ker.comap a = i.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

theorem cubicComplexAmbientFibre_chart (f : R →ₐ[ℂ] ℂ) (j : Bool) :
    coefficientProjectiveMap (Polynomial.mapRingHom f.toRingHom) ≫ cubicRelativeChartEmbedding R j =
      chartImmersion j ≫ cubicComplexAmbientFibre f := by
  let a := coefficientProjectiveMap (Polynomial.mapRingHom f.toRingHom)
  let b := coefficientProjectiveMap (Polynomial.mapRingHom (algebraMap ℂ R))
  have h : a ≫ b = 𝟙 affineBaseModel := by
    have h₀ : f.toRingHom.comp (algebraMap ℂ R) = RingHom.id ℂ := RingHom.ext f.commutes
    have h₁ : (Polynomial.mapRingHom f.toRingHom).comp (Polynomial.mapRingHom (algebraMap ℂ R)) = RingHom.id (Polynomial ℂ) := by
      rw [Polynomial.mapRingHom_comp,h₀,Polynomial.mapRingHom_id]
    change coefficientProjectiveMap _ ≫ coefficientProjectiveMap _ = _
    rw [coefficientProjectiveMap_comp,h₁,coefficientProjectiveMap_id]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [(cubicRelativeChartEmbedding_isPullback R j).w.symm,cubicComplexAmbientFibre,pullback.lift_fst,Category.comp_id]
    change a ≫ b ≫ chartImmersion j = _
    rw [← Category.assoc,h,Category.id_comp]
  · simp only [Category.assoc]
    change a ≫ cubicRelativeChartEmbedding R j ≫ cubicRelativeAmbientProjection R =
      chartImmersion j ≫ cubicComplexAmbientFibre f ≫ cubicRelativeAmbientProjection R
    have hF : cubicComplexAmbientFibre f ≫ cubicRelativeAmbientProjection R = cubicAmbientToComplex ≫ pointSpec f :=
      pullback.lift_snd _ _ _
    rw [cubicRelativeChartEmbedding_over,hF]
    have hb : a ≫ projectiveStructure (Polynomial R) = projectiveStructure (Polynomial ℂ) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f.toRingHom)) := by
      letI : Algebra (Polynomial R) (Polynomial ℂ) := (Polynomial.mapRingHom f.toRingHom).toAlgebra
      exact (coefficientProjectiveMap_isPullback (Polynomial R) (Polynomial ℂ)).w
    have hc : chartImmersion j ≫ cubicAmbientToComplex = affineStructure := (affineModelEmbedding j).w
    have hd : Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) ≫ pointSpec f :=
      (polynomialCoefficient_isPullback f.toRingHom).w
    change a ≫ projectiveStructure (Polynomial R) ≫ _ = chartImmersion j ≫ cubicAmbientToComplex ≫ _
    rw [← Category.assoc a,hb,Category.assoc,hd,← Category.assoc,← Category.assoc (chartImmersion j),hc]
    rfl

private theorem ideal_eq_of_chart_comap {I J : cubicAmbientScheme.IdealSheafData}
    (h : ∀ j, I.comap (chartImmersion j) = J.comap (chartImmersion j)) : I = J := by
  let V (p : Fin 5) := cubicCoordinateOpen (Polynomial ℂ) p
  let U (a : Bool × Fin 5) : cubicAmbientScheme.affineOpens :=
    ⟨chartImmersion a.1 ''ᵁ (V a.2).1,(V a.2).2.image_of_isOpenImmersion _⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro x _
    obtain ⟨j,y,rfl⟩ := witnessAmbientBaseCover.exists_eq x
    have hV : (⨆ i, (V i).1) = ⊤ := MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := Polynomial ℂ)
    obtain ⟨p,hp⟩ := (TopologicalSpace.IsOpenCover.mk hV).exists_mem y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(j,p),y,hp,rfl⟩
  · intro ⟨j,p⟩
    let a := chartImmersion j
    let e := a.appIso (V p).1
    have hu : (V p).1 ≤ a ⁻¹ᵁ (U (j,p)).1 := by
      intro u hu
      exact ⟨u,hu,rfl⟩
    have he : a.appLE (U (j,p)).1 (V p).1 hu = e.hom := by
      apply (cancel_mono e.inv).mp
      rw [a.appLE_appIso_inv, e.hom_inv_id]
      exact CategoryTheory.Functor.map_id _ _
    have hq := congrArg (fun K : affineBaseModel.IdealSheafData => K.ideal (V p)) (h j)
    change (I.comap a).ideal (V p) = (J.comap a).ideal (V p) at hq
    rw [pullbackIdeal_preimage_affine _ _ (U (j,p)) (V p) hu,
      pullbackIdeal_preimage_affine _ _ (U (j,p)) (V p) hu,he] at hq
    have hr := congrArg (Ideal.map e.inv.hom) hq
    rwa [Ideal.map_map,Ideal.map_map,← CommRingCat.hom_comp,e.hom_inv_id,CommRingCat.hom_id,Ideal.map_id,Ideal.map_id] at hr

theorem cubicRelativeDivisor_fibreKernel (f : R →ₐ[ℂ] ℂ) {A : CubicCoefficients R} (C₀ : RelativeClosedCubic A) :
    C₀.inclusion.ker.comap (cubicComplexAmbientFibre f) = (cubicDivisorToAmbient (A.map f.toRingHom)).ker := by
  letI : IsClosedImmersion C₀.inclusion := C₀.closed
  apply ideal_eq_of_chart_comap
  intro j
  rw [← Scheme.IdealSheafData.comap_comp,← cubicComplexAmbientFibre_chart,Scheme.IdealSheafData.comap_comp]
  have hC := comap_ker_of_isPullback C₀.inclusion _ _ _ (C₀.chart_pullback j).flip
  have hD := comap_ker_of_isPullback (cubicDivisorToAmbient (A.map f.toRingHom)) _ _ _
    (divisorChart_isPullback (A.map f.toRingHom) j).flip
  rw [hC,hD]
  apply cubicChartImmersion_coefficientKernel
  cases j
  · exact relativeChartCubic_specializes f.toRingHom A false
  · exact relativeChartCubic_specializes f.toRingHom A true

/-- Cartesian identification of the original compact cubic with the divisor
in the corresponding geometric fibre of the relative compact ambient. -/
theorem cubicRelativeDivisor_fibre (f : R →ₐ[ℂ] ℂ) {A : CubicCoefficients R} (C₀ : RelativeClosedCubic A) :
    ∃ u, IsPullback u (cubicDivisorToAmbient (A.map f.toRingHom)) C₀.inclusion (cubicComplexAmbientFibre f) := by
  letI : IsClosedImmersion C₀.inclusion := C₀.closed
  let k := cubicDivisorToAmbient (A.map f.toRingHom)
  let b := cubicComplexAmbientFibre f
  have hK : (pullback.fst b C₀.inclusion).ker = k.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).trans (cubicRelativeDivisor_fibreKernel f C₀)
  let E := closedImmersionsIso_of_sameKernel k (pullback.fst b C₀.inclusion) hK.symm
  have hE : E.hom ≫ pullback.fst b C₀.inclusion = k := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  refine ⟨E.hom ≫ pullback.snd b C₀.inclusion,(?_ : IsPullback k (E.hom ≫ pullback.snd b C₀.inclusion) b C₀.inclusion).flip⟩
  apply isPullback_of_isClosedImmersion
  · rw [← hE,Category.assoc,Category.assoc,pullback.condition]
  · exact cubicRelativeDivisor_fibreKernel f C₀

#print axioms cubicComplexAmbientFibre_chart
#print axioms cubicRelativeDivisor_fibreKernel
#print axioms cubicRelativeDivisor_fibre

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
