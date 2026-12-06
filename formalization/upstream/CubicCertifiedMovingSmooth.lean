import MumfordUpstream.CubicCertifiedStrictCenters
import MumfordUpstream.CubicRelativeMovingRegular
import MumfordUpstream.StrictTransformOutsideSmooth
import MumfordUpstream.RelativeSectionPoint
import MumfordUpstream.RelativeToricBoundaryBaseChange
import MumfordUpstream.RelativeSmoothFromComplexPoints
import MumfordUpstream.SmoothPullbackLocus

/-! The same choice of quadratic corrections produces a smooth
relative family along every certified regular parameter line. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicWitnessFiniteAffineAmbient CubicAlgebraicAmbient CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option maxRecDepth 10000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev p (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (certifiedFrameEval q))

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (Z : RelativeClosedCubic C) (D : Fin 2 → Fin 4 → BranchPolynomial R)
  (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev J := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev X := strictTransformScheme (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z

private theorem smoothLocus_congr {A B : Scheme.{0}} {a b : A ⟶ B}
    [LocallyOfFinitePresentation a] [LocallyOfFinitePresentation b] (h : a = b) :
    a.smoothLocus = b.smoothLocus := by
  subst b
  rfl

private theorem relativePointSmooth_of_chart (q : CertifiedCubicPlaneParameter)
    (g : MvPolynomial (Fin 5) R) (c : Fin 5 → ℂ)
    (χ : hypersurfaceRing g →+* ℂ)
    (hχ : χ.comp (Ideal.Quotient.mk (Ideal.span {g})) = (eval c).comp (MvPolynomial.map (certifiedFrameEval q)))
    (h : RelativeEtaleBoundaryCoordinates (certifiedFrameEval q) c g) :
    (Spec.map (CommRingCat.ofHom χ)) (IsLocalRing.closedPoint ℂ) ∈ (relativeHypersurfaceStructure g).smoothLocus := by
  obtain ⟨i,_,hi⟩ := relativeEtaleBoundary_exists_transverseDerivative _ _ _ h
  apply relativeHypersurface_mem_smoothLocus_of_partial g i
  change χ (Ideal.Quotient.mk _ (pderiv i g)) ∉ IsLocalRing.maximalIdeal ℂ
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
  change (χ.comp (Ideal.Quotient.mk _)) (pderiv i g) ≠ 0
  rw [hχ,RingHom.comp_apply,← pderiv_map]
  exact hi

private theorem certifiedStrictMovingSmooth_onSection (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (q : CertifiedCubicPlaneParameter) (j : Fin 2) (x : Spec (.of ℂ) ⟶ X Z D hD)
    (hx : (x ≫ J Z D hD) ≫ (M D hD).toBase = p q ≫ cubicRelativeSection (certifiedRelativeCenter j)) :
    x (IsLocalRing.closedPoint ℂ) ∈ (f Z D hD).smoothLocus := by
  obtain ⟨k,Y,u,v,y,χ,c,hu,hv,hy,hy',hBase,_,hχ,h⟩ := hCharts q j x hx
  let : Etale u := hu
  let : Etale v := hv
  let t := y (IsLocalRing.closedPoint ℂ)
  have ht : v t ∈ (relativeHypersurfaceStructure _).smoothLocus := by
    change (y ≫ v) (IsLocalRing.closedPoint ℂ) ∈ _
    rw [hy']
    exact relativePointSmooth_of_chart q _ c χ hχ h
  have hLoc : t ∈ (v ≫ relativeHypersurfaceStructure _).smoothLocus := by
    rw [← preimage_smoothLocus_eq v]
    exact ht
  have hx' : t ∈ u ⁻¹ᵁ (f Z D hD).smoothLocus := by
    rw [preimage_smoothLocus_eq u,smoothLocus_congr hBase]
    exact hLoc
  change (y ≫ u) (IsLocalRing.closedPoint ℂ) ∈ (f Z D hD).smoothLocus at hx'
  rwa [hy] at hx'

/-- Every point of the actual fibre with the two specified singular
sections is in the relative smooth locus of the corrected model. -/
theorem certifiedStrictMovingSmooth_atPoint (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆
      Set.range (movingSectionAmbientPoint q.val.rows q.val.2))
    (x : Spec (.of ℂ) ⟶ X Z D hD) (hx : x ≫ f Z D hD = p q) :
    x (IsLocalRing.closedPoint ℂ) ∈ (f Z D hD).smoothLocus := by
  let m := M D hD
  let j := J Z D hD
  let b := cubicRelativeAmbientProjection R
  let a := (x ≫ j) ≫ m.toBase
  let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  let : IsClosedImmersion Z.inclusion := Z.closed
  let : IsProper m.toBase := certifiedRelativeCorrectedModification_proper D hD
  let : IsLocallyNoetherian (cubicRelativeAmbient R) := LocallyOfFiniteType.isLocallyNoetherian b
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let w := pullback.fst m.toBase Z.inclusion
  let : IsClosedImmersion w := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase Z.inclusion))
  let : IsLocallyNoetherian (pullback m.toBase Z.inclusion) := LocallyOfFiniteType.isLocallyNoetherian w
  let : QuasiCompact (strictTransformParameter m.toBase Z.inclusion m.outside) := inferInstanceAs
    (QuasiCompact ((strictTransformOffOpen m.toBase Z.inclusion m.outside).ι ≫ w))
  have ha : a ≫ b = p q := by
    change ((x ≫ j) ≫ m.toBase) ≫ b = p q
    rw [Category.assoc,Category.assoc]
    exact hx
  have hOut : (m.outside : Set (cubicRelativeAmbient R)) =
      (Set.range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
        Set.range (cubicRelativeSection (certifiedRelativeCenter 1)))ᶜ :=
    cubicRelativeCorrectedModification_outside_carrier certifiedRelativeFrameEquiv certifiedRelativeCenter
      certifiedRelativeFrameEquiv_origin D hD
  by_cases hO : a cp ∈ m.outside
  · obtain ⟨u,hu,hL⟩ := strictTransformSmoothLocus_outside m Z.inclusion b x hO
    have hu' : u ≫ relativeOriginalCubicStructure Z = p q :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hu).trans ha)
    have hN (i : Fin 2) : (u ≫ Z.inclusion) cp ∉ Set.range (cubicRelativeSection (certifiedRelativeCenter i)) := by
      rw [hu]
      have hT : a cp ∈ (m.outside : Set (cubicRelativeAmbient R)) := hO
      rw [hOut] at hT
      fin_cases i
      · exact fun h => hT (Or.inl h)
      · exact fun h => hT (Or.inr h)
    exact hL.mpr (relativeOriginalCubic_smooth_off_movingSections Z q hJ u hu' hN)
  · have hT : a cp ∉ (m.outside : Set (cubicRelativeAmbient R)) := hO
    rw [hOut,Set.mem_compl_iff,not_not] at hT
    have hS (i : Fin 2) (hi : a cp ∈ Set.range (cubicRelativeSection (certifiedRelativeCenter i))) :
        x cp ∈ (f Z D hD).smoothLocus := by
      have hA := cubicRelativeSection_point (certifiedRelativeCenter i) a hi
      rw [ha] at hA
      exact certifiedStrictMovingSmooth_onSection Z D hD hCharts q i x hA
    exact hT.elim (hS 0) (hS 1)

/-- A base change all of whose complex points have the certified
Jacobian locus is smooth everywhere. This applies to the principal line. -/
theorem certifiedStrictMovingSmooth_of_baseChange (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    {B : Scheme.{0}} (g : B ⟶ Spec (.of R)) (b : B ⟶ Spec (.of ℂ)) [LocallyOfFiniteType b]
    (hB : ∀ (y : Spec (.of ℂ) ⟶ B), y ≫ b = 𝟙 _ →
      ∃ q : CertifiedCubicPlaneParameter, y ≫ g = p q ∧
        cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆
          Set.range (movingSectionAmbientPoint q.val.rows q.val.2)) :
    Smooth (pullback.snd (f Z D hD) g) := by
  let a := pullback.fst (f Z D hD) g
  let s := pullback.snd (f Z D hD) g
  apply relativeSmooth_of_closedPoint_smoothLocus s b
  intro x hx
  obtain ⟨q,hq,hJ⟩ := hB (x ≫ s) ((Category.assoc _ _ _).trans hx)
  have ha : (x ≫ a) ≫ f Z D hD = p q := by
    simp only [a,s] at hq ⊢
    rwa [Category.assoc,pullback.condition,← Category.assoc]
  have h := certifiedStrictMovingSmooth_atPoint Z D hD hCharts q hJ (x ≫ a) ha
  exact pullback_snd_mem_smoothLocus (f Z D hD) g h

#print axioms certifiedStrictMovingSmooth_atPoint
#print axioms certifiedStrictMovingSmooth_of_baseChange

end
end MumfordUpstream.CubicAmbientTopology
