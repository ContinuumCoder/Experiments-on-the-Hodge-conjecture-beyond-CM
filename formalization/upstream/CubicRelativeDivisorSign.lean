import MumfordUpstream.CubicRelativeClosedDivisor
import MumfordUpstream.CubicRelativeAmbientSign
import MumfordUpstream.CubicCompactDivisorSignScheme

/-! The homogeneous covering sign preserves the relative cubic divisor over its coefficient scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition
open CubicAlgebraicEquations CubicAlgebraicDivisorCharts CubicAlgebraicCoverScale
open Mumford.CubicDivisorTransition

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

private theorem coefficientMap_chartSign {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    coefficientProjectiveMap f ≫ chartSign R = chartSign S ≫ coefficientProjectiveMap f := by
  have h := coefficientProjectiveMap_diagonal f (signScales R)
  have hs : (fun j => Units.map f (signScales R j)) = signScales S := by
    funext j
    apply Units.ext
    by_cases h : j = 4 <;> simp [signScales,h]
  rwa [hs] at h

variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem relativeChartSign_comm (j : Bool) :
    cubicRelativeChartEmbedding R j ≫ cubicRelativeAmbientSign R =
      chartSign (Polynomial R) ≫ cubicRelativeChartEmbedding R j := by
  let σ := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  let a := pullback.fst cubicAmbientToComplex σ
  let π := cubicRelativeAmbientProjection R
  let e := cubicRelativeChartEmbedding R j
  let s := chartSign (Polynomial R)
  have he : e ≫ a = relativeChartToOriginalChart R ≫ chartImmersion j := pullback.lift_fst _ _ _
  have hS : relativeChartToOriginalChart R ≫ chartSign chartBase = s ≫ relativeChartToOriginalChart R :=
    coefficientMap_chartSign (Polynomial.mapRingHom (algebraMap ℂ R))
  apply pullback.hom_ext
  · change (e ≫ cubicRelativeAmbientSign R) ≫ a = (s ≫ e) ≫ a
    rw [Category.assoc,Category.assoc,cubicRelativeAmbientSign_fst,← Category.assoc e,he,
      Category.assoc,cubicAmbientSign_chart,← Category.assoc,hS,Category.assoc]
  · change (e ≫ cubicRelativeAmbientSign R) ≫ π = (s ≫ e) ≫ π
    rw [Category.assoc,Category.assoc,cubicRelativeAmbientSign_over,cubicRelativeChartEmbedding_over]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) (projectiveDiagonalIso_over (signScales (Polynomial R))))).symm

private theorem relativeChartForm_sign (A : CubicCoefficients R) (b : Bool) :
    coordinateScaleGraded (signScales (Polynomial R)) (relativeChartCubicForm A b : MvPolynomial (Fin 5) (Polynomial R)) =
      C (↑(1 : (Polynomial R)ˣ) : Polynomial R) * (relativeChartCubicForm A b).val := by
  let g := coordinateScaleGraded (signScales (Polynomial R))
  let i : R →+* MvPolynomial (Fin 5) (Polynomial R) := MvPolynomial.C.comp Polynomial.C
  have hc : (A.map i).map g.toRingHom = A.map i := by
    simp [CubicCoefficients.map,LinearCoefficients.map,i,g]
  have h0 : g (X 0) = X 0 := by simp [g,signScales]
  have h1 : g (X 1) = X 1 := by simp [g,signScales]
  have h2 : g (X 2) = X 2 := by simp [g,signScales]
  have h3 : g (X 3) = X 3 := by simp [g,signScales]
  have h4 : g (X 4) = -X 4 := by simp [g,signScales]
  have hC : g (C Polynomial.X) = C Polynomial.X := coordinateScaleGraded_C _ _
  cases b
  · change g (finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      C (1 : Polynomial R) * finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    have h := map_finiteEquation g.toRingHom (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    exact h.trans (by
      change finiteEquation ((A.map i).map g.toRingHom) (g (C Polynomial.X))
          (g (X 0)) (g (X 1)) (g (X 2)) (g (X 3)) (g (X 4)) = _
      rw [hc]
      simp only [hC,h0,h1,h2,h3,h4,map_one,one_mul,finiteEquation,neg_sq])
  · change g (infinityEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      C (1 : Polynomial R) * infinityEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    have h := map_infinityEquation g.toRingHom (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    exact h.trans (by
      change infinityEquation ((A.map i).map g.toRingHom) (g (C Polynomial.X))
          (g (X 0)) (g (X 1)) (g (X 2)) (g (X 3)) (g (X 4)) = _
      rw [hc]
      simp only [hC,h0,h1,h2,h3,h4,map_one,one_mul,infinityEquation,neg_sq])

variable (A : CubicCoefficients R) (Z : RelativeClosedCubic A)

theorem exists_relativeClosedCubic_sign : ∃ c : Z.scheme ⟶ Z.scheme,
    c ≫ Z.inclusion = Z.inclusion ≫ cubicRelativeAmbientSign R := by
  let : IsClosedImmersion Z.inclusion := Z.closed
  let X (j : Bool) := cubicChart (relativeChartCubicForm A j)
  let i (j : Bool) := cubicChartImmersion (relativeChartCubicForm A j)
  let a := cubicRelativeChartEmbedding R
  let : ∀ j, IsOpenImmersion (Z.chart j) := fun j => MorphismProperty.of_isPullback (Z.chart_pullback j).flip inferInstance
  let C₀ : Z.scheme.OpenCover := Scheme.Cover.mkOfCovers Bool X Z.chart (by
    intro z
    have hz := cubicRelativeChartEmbedding_cover R
    have h : Z.inclusion z ∈ (a false).opensRange ⊔ (a true).opensRange := hz.symm ▸ (show Z.inclusion z ∈ ⊤ from trivial)
    have hRange (j : Bool) : (Z.chart j).opensRange = Z.inclusion ⁻¹ᵁ (a j).opensRange := by
      simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
        IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (Z.chart_pullback j).flip (⊤ : (relativeBaseChart R).Opens)
    rcases h with h | h
    · have hZ : z ∈ (Z.chart false).opensRange := by rw [hRange false]; exact h
      exact ⟨false,hZ⟩
    · have hZ : z ∈ (Z.chart true).opensRange := by rw [hRange true]; exact h
      exact ⟨true,hZ⟩) (fun j => inferInstance)
  let d (j : Bool) := (cubicChartScaleIso (relativeChartCubicForm A j) (relativeChartCubicForm A j)
    (signScales (Polynomial R)) 1 (relativeChartForm_sign A j)).hom
  have hd (j : Bool) : d j ≫ i j = i j ≫ chartSign (Polynomial R) :=
    cubicChartScaleIso_hom_immersion _ _ _ _ _
  have hLoc (j : Bool) : (d j ≫ Z.chart j) ≫ Z.inclusion = Z.chart j ≫ Z.inclusion ≫ cubicRelativeAmbientSign R := by
    change (d j ≫ Z.chart j) ≫ Z.inclusion = Z.chart j ≫ Z.inclusion ≫ cubicRelativeAmbientSign R
    rw [Category.assoc,(Z.chart_pullback j).w,← Category.assoc,hd,Category.assoc,
      ← relativeChartSign_comm,← Category.assoc,← (Z.chart_pullback j).w,Category.assoc]
  let f (j : Bool) := d j ≫ Z.chart j
  have hf (j : Bool) : f j ≫ Z.inclusion = Z.chart j ≫ Z.inclusion ≫ cubicRelativeAmbientSign R := hLoc j
  have hCompat (j k : Bool) : pullback.fst (Z.chart j) (Z.chart k) ≫ f j =
      pullback.snd (Z.chart j) (Z.chart k) ≫ f k := by
    apply (cancel_mono Z.inclusion).mp
    let p := pullback.fst (Z.chart j) (Z.chart k)
    let q := pullback.snd (Z.chart j) (Z.chart k)
    calc
      (p ≫ f j) ≫ Z.inclusion = (p ≫ Z.chart j) ≫ Z.inclusion ≫ cubicRelativeAmbientSign R := by
        exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (hf j)).trans (Category.assoc _ _ _).symm)
      _ = (q ≫ Z.chart k) ≫ Z.inclusion ≫ cubicRelativeAmbientSign R :=
        congrArg (· ≫ Z.inclusion ≫ cubicRelativeAmbientSign R) pullback.condition
      _ = (q ≫ f k) ≫ Z.inclusion := by
        exact ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (hf k)).trans (Category.assoc _ _ _).symm)).symm
  let c := C₀.glueMorphisms f hCompat
  refine ⟨c,?_⟩
  apply C₀.hom_ext
  intro j
  change Bool at j
  change Z.chart j ≫ (c ≫ Z.inclusion) = Z.chart j ≫ Z.inclusion ≫ cubicRelativeAmbientSign R
  have hc : Z.chart j ≫ c = f j := C₀.ι_glueMorphisms f hCompat j
  rw [← Category.assoc,hc,hf]

#print axioms exists_relativeClosedCubic_sign

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
