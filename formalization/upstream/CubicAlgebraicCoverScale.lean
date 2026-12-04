import MumfordUpstream.CubicAlgebraicDivisorCharts
import Mumford.QuadraticCoverEtale

/-! Scaling the covering coordinate identifies the two algebraic compact
cubic charts. The comparison is over the parameter ring after its finite
étale square-root extension and preserves the projective equations. -/

namespace MumfordUpstream.CubicAlgebraicCoverScale

open AlgebraicGeometry CategoryTheory HomogeneousIdeal Graded MvPolynomial
open Mumford.CubicDivisorTransition
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicEquations CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev qGrading := @GradedQuotient.HomogeneousIdeal.quotientGrading
private abbrev qMk := @GradedQuotient.HomogeneousIdeal.quotientGradingHom
private abbrev qMap := @GradedQuotient.HomogeneousIdeal.quotientGradingMap

section GradedScale

variable {R : Type} [CommRing R]

private abbrev A := gradedCoordinates R

private theorem quotientMk_map_irrelevant_le (I : HomogeneousIdeal (A (R := R))) :
    A₊.map (qMk I) ≤ (qGrading I)₊ := by
  apply (HomogeneousIdeal.map_le_iff_le_comap (qMk I)).2
  intro x hx
  change qMk I x ∈ (qGrading I)₊
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx ⊢
  rw [← (qMk I).map_directSumDecompose, hx, map_zero]

private theorem quotientScale_irrelevant {I J : HomogeneousIdeal (A (R := R))}
    (d : Fin 5 → Rˣ) (h : I.toIdeal ≤ J.toIdeal.comap (coordinateScaleGraded d).toRingHom) :
    (qGrading J)₊ ≤ (qGrading I)₊.map (qMap (coordinateScaleGraded d) I J h) := by
  let f := coordinateScaleGraded d
  let g := qMap f I J h
  have hcomp : (qMk J).comp f = g.comp (qMk I) := by
    apply DFunLike.ext
    intro x
    exact (GradedQuotient.HomogeneousIdeal.quotientGradingMap_mk f I J h x).symm
  have hJ := GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le J
  have ho := HomogeneousIdeal.irrelevant_le_map_comp (coordinateScale_irrelevant_le d) hJ
  rw [show (qMk J).comp (coordinateScaleGraded d) = g.comp (qMk I) from hcomp, HomogeneousIdeal.map_comp] at ho
  exact ho.trans (HomogeneousIdeal.map_mono g (quotientMk_map_irrelevant_le I))

private theorem scale_ideal_le (F G : (A (R := R)) 3) (d : Fin 5 → Rˣ) (u : Rˣ)
    (h : coordinateScaleGraded d (F : MvPolynomial (Fin 5) R) = C (u : R) * G.val) :
    (cubicIdeal F).toIdeal ≤ (cubicIdeal G).toIdeal.comap (coordinateScaleGraded d).toRingHom := by
  apply Ideal.span_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  change coordinateScaleGraded d (F : MvPolynomial (Fin 5) R) ∈ (cubicIdeal G).toIdeal
  rw [h]
  exact (cubicIdeal G).toIdeal.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))

private theorem scale_inverse_eq (F G : (A (R := R)) 3) (d : Fin 5 → Rˣ) (u : Rˣ)
    (h : coordinateScaleGraded d (F : MvPolynomial (Fin 5) R) = C (u : R) * G.val) :
    coordinateScaleGraded (fun i => (d i)⁻¹) (G : MvPolynomial (Fin 5) R) = C (↑u⁻¹ : R) * F.val := by
  let f := coordinateScaleGraded d
  let g := coordinateScaleGraded (fun i => (d i)⁻¹)
  have hi : g (f F.val) = F.val := DFunLike.congr_fun (coordinateScaleCompInv d) F.val
  rw [show f F.val = _ from h,map_mul,coordinateScaleGraded_C] at hi
  rw [← hi, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- A unit multiple of an equation defines the same closed projective
subscheme after a diagonal change in the homogeneous variables. -/
def cubicChartScaleIso (F G : (A (R := R)) 3) (d : Fin 5 → Rˣ) (u : Rˣ)
    (h : coordinateScaleGraded d (F : MvPolynomial (Fin 5) R) = C (u : R) * G.val) :
    cubicChart G ≅ cubicChart F := by
  let hfg := scale_ideal_le F G d u h
  let hgf := scale_ideal_le G F (fun i => (d i)⁻¹) u⁻¹ (scale_inverse_eq F G d u h)
  let f := qMap (coordinateScaleGraded d) (cubicIdeal F) (cubicIdeal G) hfg
  let g := qMap (coordinateScaleGraded (fun i => (d i)⁻¹)) (cubicIdeal G) (cubicIdeal F) hgf
  have hf : (qGrading (cubicIdeal G))₊ ≤ (qGrading (cubicIdeal F))₊.map f := quotientScale_irrelevant d hfg
  have hg : (qGrading (cubicIdeal F))₊ ≤ (qGrading (cubicIdeal G))₊.map g := quotientScale_irrelevant _ hgf
  have hGF : g.comp f = GradedRingHom.id _ := by
    apply DFunLike.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (f (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk _ y
    simp only [f,g,GradedQuotient.HomogeneousIdeal.quotientGradingMap_mk]
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (coordinateScaleCompInv d) y)
  have hFG : f.comp g = GradedRingHom.id _ := by
    apply DFunLike.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f (g (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk _ y
    simp only [f,g,GradedQuotient.HomogeneousIdeal.quotientGradingMap_mk]
    have he : coordinateScaleGraded (fun i => ((d i)⁻¹)⁻¹)
        (coordinateScaleGraded (fun i => (d i)⁻¹) y) = y :=
      DFunLike.congr_fun (coordinateScaleCompInv (fun i => (d i)⁻¹)) y
    exact congrArg (Ideal.Quotient.mk _) (by simpa only [inv_inv] using he)
  refine { hom := Proj.map f hf, inv := Proj.map g hg, hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [← Proj.map_comp]
    have he : ∀ (k : qGrading (cubicIdeal G) →+*ᵍ qGrading (cubicIdeal G))
        (hk : (qGrading (cubicIdeal G))₊ ≤ (qGrading (cubicIdeal G))₊.map k),
        k = GradedRingHom.id _ → Proj.map k hk = 𝟙 _ := by
      intro k hk h
      subst k
      exact Proj.map_id
    exact he _ _ hFG
  · rw [← Proj.map_comp]
    have he : ∀ (k : qGrading (cubicIdeal F) →+*ᵍ qGrading (cubicIdeal F))
        (hk : (qGrading (cubicIdeal F))₊ ≤ (qGrading (cubicIdeal F))₊.map k),
        k = GradedRingHom.id _ → Proj.map k hk = 𝟙 _ := by
      intro k hk h
      subst k
      exact Proj.map_id
    exact he _ _ hGF

/-- The chart isomorphism is the restriction of the actual ambient
projective isomorphism on the homogeneous coordinates. -/
theorem cubicChartScaleIso_hom_immersion (F G : (A (R := R)) 3) (d : Fin 5 → Rˣ) (u : Rˣ)
    (h : coordinateScaleGraded d (F : MvPolynomial (Fin 5) R) = C (u : R) * G.val) :
    (cubicChartScaleIso F G d u h).hom ≫ cubicChartImmersion F =
      cubicChartImmersion G ≫ (projectiveDiagonalIso d).hom := by
  let hfg := scale_ideal_le F G d u h
  let f := qMap (coordinateScaleGraded d) (cubicIdeal F) (cubicIdeal G) hfg
  change Proj.map f _ ≫ Proj.map (qMk (cubicIdeal F)) _ =
    Proj.map (qMk (cubicIdeal G)) _ ≫ Proj.map (coordinateScaleGraded d) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  have he : f.comp (qMk (cubicIdeal F)) = (qMk (cubicIdeal G)).comp (coordinateScaleGraded d) := by
    apply DFunLike.ext
    intro x
    exact GradedQuotient.HomogeneousIdeal.quotientGradingMap_mk _ _ _ hfg x
  congr 1

end GradedScale

section CoveringScale

open Mumford.QuadraticCover

variable {R : Type} [CommRing R]

private def normalizedForm (A : CubicCoefficients ℂ) [Algebra ℂ R] (b : Bool) :
    (gradedCoordinates (Polynomial R)) 3 :=
  ⟨MvPolynomial.map (Polynomial.mapRingHom (algebraMap ℂ R)) (cubicChartForm A b),
    (cubicChartForm A b).property.map _⟩

private def branchScaledForm (F : (gradedCoordinates R) 3) (c : R) : (gradedCoordinates R) 3 :=
  ⟨C c * F.val + C (1-c) * (X 0 * X 4^2),
    (F.property.C_mul c).add (((isHomogeneous_X R (0 : Fin 5)).mul
      ((isHomogeneous_X R (4 : Fin 5)).pow 2)).C_mul (1-c))⟩

private def coverScales (s : Rˣ) : Fin 5 → Rˣ := fun i => if i = 4 then s else 1

private abbrev restrictedComplexAlgebra : Algebra ℂ ParameterSquareRootRing :=
  ((algebraMap ParameterRing ParameterSquareRootRing).comp (algebraMap ℂ ParameterRing)).toAlgebra

local instance : Algebra ℂ ParameterSquareRootRing := restrictedComplexAlgebra

private theorem normalizedForm_equation [Algebra ℂ R] (A : CubicCoefficients ℂ) (b : Bool) :
    let k : ℂ →+* MvPolynomial (Fin 5) (Polynomial R) := C.comp (Polynomial.C.comp (algebraMap ℂ R))
    (normalizedForm (R := R) A b).val = if b then
      infinityEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
      else finiteEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4) := by
  intro k
  let j : MvPolynomial (Fin 5) (Polynomial ℂ) →+* MvPolynomial (Fin 5) (Polynomial R) :=
    MvPolynomial.map (Polynomial.mapRingHom (algebraMap ℂ R))
  let l : ℂ →+* MvPolynomial (Fin 5) (Polynomial ℂ) := C.comp Polynomial.C
  have hk : (A.map l).map j = A.map k := by
    change A.map (fun x => j (l x)) = A.map k
    congr 1
    funext x
    change MvPolynomial.map _ (C (Polynomial.C x)) = C (Polynomial.C (algebraMap ℂ R x))
    simp
  cases b
  · change j (finiteEquation (A.map l) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) = _
    rw [map_finiteEquation,hk]
    simp [j]
  · change j (infinityEquation (A.map l) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) = _
    rw [map_infinityEquation,hk]
    simp [j]

private theorem coveringScale_normalized_form [Algebra ℂ R] (A : CubicCoefficients ℂ) (b : Bool)
    (t : (Polynomial R)ˣ) :
    coordinateScaleGraded (coverScales t) (normalizedForm (R := R) A b).val =
      (normalizedForm (R := R) A b).val + (C ((t : Polynomial R)^2) - 1) * (X 0 * X 4^2) := by
  let f := coordinateScaleGraded (coverScales t)
  let k : ℂ →+* MvPolynomial (Fin 5) (Polynomial R) := C.comp (Polynomial.C.comp (algebraMap ℂ R))
  have hk : (A.map k).map f.toRingHom = A.map k := by
    change A.map (fun x => f (k x)) = A.map k
    congr 1
    funext x
    exact coordinateScaleGraded_C _ _
  have hFixed (i : Fin 5) (hi : i ≠ 4) : f (X i) = X i := by
    simp [f,coverScales,hi]
  have h4 : f (X 4) = C (t : Polynomial R) * X 4 := by simp [f,coverScales]
  have hz : f (C (Polynomial.X : Polynomial R)) = C Polynomial.X := coordinateScaleGraded_C _ _
  have hp : C ((t : Polynomial R)^2) = (C (t : Polynomial R) : MvPolynomial (Fin 5) (Polynomial R))^2 := map_pow C _ _
  change f _ = _
  rw [normalizedForm_equation]
  cases b
  · change f.toRingHom (finiteEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      finiteEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4) +
        (C ((t : Polynomial R)^2) - 1) * (X 0 * X 4^2)
    rw [map_finiteEquation,hk]
    simp only [GradedRingHom.coe_toRingHom, hz, hFixed 0 (by decide), hFixed 1 (by decide),
      hFixed 2 (by decide), hFixed 3 (by decide), h4, hp, finiteEquation]
    ring
  · change f.toRingHom (infinityEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      infinityEquation (A.map k) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4) +
        (C ((t : Polynomial R)^2) - 1) * (X 0 * X 4^2)
    rw [map_infinityEquation,hk]
    simp only [GradedRingHom.coe_toRingHom, hz, hFixed 0 (by decide), hFixed 1 (by decide),
      hFixed 2 (by decide), hFixed 3 (by decide), h4, hp, infinityEquation]
    ring

private theorem normalizedChartForms_scale [Algebra ℂ R] (A : CubicCoefficients ℂ) (b : Bool) (s : Rˣ) :
    let t : (Polynomial R)ˣ := Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom s
    coordinateScaleGraded (coverScales t) (branchScaledForm (normalizedForm (R := R) A b) ((t : Polynomial R)^2)).val =
      C ((t ^ 2 : (Polynomial R)ˣ) : Polynomial R) * (normalizedForm (R := R) A b).val := by
  intro t
  let f := coordinateScaleGraded (coverScales t)
  let F := (normalizedForm (R := R) A b).val
  let T : MvPolynomial (Fin 5) (Polynomial R) := X (0 : Fin 5) * X (4 : Fin 5)^2
  let c := (t : Polynomial R)^2
  have hx0 : f (X 0) = X 0 := by simp [f,coverScales]
  have hx4 : f (X 4) = C (t : Polynomial R) * X 4 := by simp [f,coverScales]
  have hp : C c = (C (t : Polynomial R) : MvPolynomial (Fin 5) (Polynomial R))^2 := map_pow C _ _
  have hT : f T = C c * T := by
    change f (X 0 * X 4^2) = C c * (X 0 * X 4^2)
    rw [map_mul,map_pow,hx0,hx4,hp]
    ring
  have hF : f F = F + (C c - 1) * T := coveringScale_normalized_form A b t
  have hC (x : Polynomial R) : f (C x) = C x := coordinateScaleGraded_C _ _
  change f (C c * F + C (1-c) * T) = C c * F
  simp only [map_add,map_mul,hC,hT,hF,map_sub,map_one]
  ring

/-- The projective charts of the Gaussian model before and after
normalization become isomorphic over the parameter square-root ring. -/
def parameterRoot_chartIso (A : CubicCoefficients ℂ) (b : Bool) :
    let R := ParameterSquareRootRing
    let F := normalizedForm (R := R) A b
    let c : Polynomial R := Polynomial.C (algebraMap ParameterRing R (parameterUnit : ParameterRing))
    cubicChart F ≅ cubicChart (branchScaledForm F c) := by
  intro R F c
  let s := rootUnit parameterUnit
  let t : (Polynomial R)ˣ := Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom s
  have ht : (t : Polynomial R)^2 = c := by
    change (Polynomial.C (s : R))^2 = _
    rw [← map_pow, rootUnit_sq]
  have h : coordinateScaleGraded (coverScales t) (branchScaledForm F c).val =
      C ((t ^ 2 : (Polynomial R)ˣ) : Polynomial R) * F.val := by
    rw [← ht]
    exact normalizedChartForms_scale A b s
  exact cubicChartScaleIso (branchScaledForm F c) F (coverScales t) (t ^ 2) h

end CoveringScale

#print axioms cubicChartScaleIso
#print axioms cubicChartScaleIso_hom_immersion
#print axioms parameterRoot_chartIso

end

end MumfordUpstream.CubicAlgebraicCoverScale
