import MumfordUpstream.CubicRelativeProjectiveCharts
import MumfordUpstream.CubicAmbientIntegral
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import OAI.AlgebraicGeometry.NumericalDimension.ProjectiveCurves

/-! The actual relative projective bundle is integral over integral coefficients. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projectiveCoordinates_integral (A : Type) [CommRing A] [IsDomain A] :
    IsIntegral (Proj (gradedCoordinates A)) := by
  apply OAI.NumericalDimensionOneCurveAux.proj_integral
  intro h
  have hx : X (0 : Fin 5) ∈ HomogeneousIdeal.irrelevant (gradedCoordinates A) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (gradedCoordinates A) (Nat.zero_lt_succ 0) (MvPolynomial.isHomogeneous_X A 0)
  rw [h] at hx
  change X (0 : Fin 5) ∈ (⊥ : HomogeneousIdeal (gradedCoordinates A)).toIdeal at hx
  rw [HomogeneousIdeal.toIdeal_bot,Ideal.mem_bot] at hx
  exact X_ne_zero (0 : Fin 5) hx

variable (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]

theorem cubicRelativeAmbient_isIntegral : IsIntegral (cubicRelativeAmbient R) := by
  let a := pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  let j := cubicRelativeChartEmbedding R
  let U (i : Bool) := Set.range (j i)
  have hOp (i : Bool) : IsOpen (U i) := (j i).isOpenEmbedding.isOpen_range
  have hRead (i : Bool) : (j i).opensRange = a ⁻¹ᵁ (chartImmersion i).opensRange := by
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (cubicRelativeChartEmbedding_isPullback R i)
        (⊤ : affineBaseModel.Opens)
  let : Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
    constructor
    intro y
    exact ⟨⟨⊥,Ideal.isPrime_bot⟩,Subsingleton.elim _ y⟩
  let : Surjective a := inferInstance
  have hBoth : (U false ∩ U true).Nonempty := by
    let : IsIntegral puncturedBaseModel := projectiveCoordinates_integral overlapBase
    obtain ⟨x⟩ := (inferInstance : Nonempty puncturedBaseModel)
    obtain ⟨y,hy⟩ := (show Surjective a from inferInstance).surj (overlapImmersion x)
    refine ⟨y,?_⟩
    have h (i : Bool) : y ∈ (j i).opensRange := by
      rw [hRead]
      change a y ∈ (chartImmersion i).opensRange
      rw [hy]
      exact ⟨overlapToChart i x,congrArg (fun f => f x) (ambientChartOverlap_comm i)⟩
    exact ⟨h false,h true⟩
  have hCover (x : cubicRelativeAmbient R) : x ∈ U false ∨ x ∈ U true := by
    have h := cubicRelativeChartEmbedding_cover R
    change x ∈ (j false).opensRange ⊔ (j true).opensRange
    rw [h]
    trivial
  let : IsIntegral (relativeBaseChart R) := projectiveCoordinates_integral (Polynomial R)
  have hIrr (i : Bool) : IsIrreducible (U i) := by
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (relativeBaseChart R)).image
      (j i) (j i).continuous.continuousOn
  have hDense : Dense (U false ∩ U true) := by
    have hF := subset_closure_inter_of_isPreirreducible_of_isOpen (hIrr false).2 (hOp true) hBoth
    have hT := subset_closure_inter_of_isPreirreducible_of_isOpen (hIrr true).2 (hOp false)
      (Set.inter_comm (U false) (U true) ▸ hBoth)
    intro x
    rcases hCover x with hx | hx
    · exact hF hx
    · rw [Set.inter_comm]; exact hT hx
  have hI : IsIrreducible (U false ∩ U true) := ⟨hBoth,
    (hIrr false).2.open_subset ((hOp false).inter (hOp true)) Set.inter_subset_left⟩
  let : IrreducibleSpace (cubicRelativeAmbient R) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (cubicRelativeAmbient R))
    rw [← hDense.closure_eq]
    exact hI.closure)
  have hR (x : cubicRelativeAmbient R) : _root_.IsReduced ((cubicRelativeAmbient R).presheaf.stalk x) := by
    obtain ⟨i,y,rfl⟩ : ∃ i y, j i y = x := by
      rcases hCover x with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact ⟨false,y,hy⟩
      · exact ⟨true,y,hy⟩
    let e := asIso ((j i).stalkMap y)
    exact isReduced_of_injective e.commRingCatIsoToRingEquiv e.commRingCatIsoToRingEquiv.injective
  let (x : cubicRelativeAmbient R) : _root_.IsReduced ((cubicRelativeAmbient R).presheaf.stalk x) := hR x
  let : IsReduced (cubicRelativeAmbient R) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms cubicRelativeAmbient_isIntegral

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
