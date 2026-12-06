import MumfordUpstream.CubicRelativeStrictCenterSmooth
import MumfordUpstream.CubicCertifiedRelativeCorrectedEquation
import MumfordUpstream.CubicRelativeStrictChartIdeal

/-! The compact strict family is smooth at every point above its two corrected sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "R" => CertifiedFrameRing

private abbrev coefficients := framedCoefficients.map frameToCertified
private abbrev F (D : Fin 2 → Fin 4 → BranchPolynomial R) (j : Fin 2) : MvPolynomial NewtonVariable R :=
  X NewtonVariable.z ^ 2 + rename branchToNewton (branchCorrection (D j) (certifiedRelativeFramedBranch j))

private theorem renameNewtonEquation {A : Type} [CommRing A] (G : BranchPolynomial A) :
    rename variableIndex (X NewtonVariable.z ^ 2 + rename branchToNewton G) =
      X (0 : Fin 5) ^ 2 + rename branchNewtonIndex G := by
  rw [map_add,map_pow,rename_X,rename_rename]
  rfl

private theorem renamedNewton (D : Fin 2 → Fin 4 → BranchPolynomial R) (j : Fin 2) :
    rename variableIndex (F D j) = certifiedRelativeNewtonEquation (D j) j :=
  renameNewtonEquation (branchCorrection (D j) (certifiedRelativeFramedBranch j))

private abbrev M (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :=
  certifiedRelativeCorrectedModification D hD
private abbrev strict (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (C₀ : RelativeClosedCubic coefficients) := strictTransformScheme (M D hD).toBase C₀.inclusion (M D hD).outside
private abbrev incl (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (C₀ : RelativeClosedCubic coefficients) := strictTransformInclusion (M D hD).toBase C₀.inclusion (M D hD).outside

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

/-- One choice of the two quadratic corrections works simultaneously at both
centers and at every complex parameter with the certified Newton faces. -/
theorem exists_certifiedStrictCenterSmooth (C₀ : RelativeClosedCubic coefficients) :
    ∃ (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2),
    ∀ (q : CertifiedCubicPlaneParameter) (j : Fin 2) (x : Spec (.of ℂ) ⟶ strict D hD C₀),
      (x ≫ incl D hD C₀) ≫ (M D hD).toBase =
        Spec.map (CommRingCat.ofHom (certifiedFrameEval q)) ≫ cubicRelativeSection (certifiedRelativeCenter j) →
      x (IsLocalRing.closedPoint ℂ) ∈ (relativeCubicStrictStructure certifiedRelativeFrameEquiv
        certifiedRelativeCenter certifiedRelativeFrameEquiv_origin D hD coefficients C₀).smoothLocus := by
  choose D hLast hD hCharts using exists_certifiedRelativeStrictChartIdeal
  refine ⟨D,hD,?_⟩
  intro q j x hx
  obtain ⟨B,f,g,a,b,ha,hb,hf,hg,hI,hScalar,hEq,point,hp₀,hp₁⟩ := exists_certifiedRelativeCommonModification D hD j
  let b' := b ≫ (relativeToricBlowupIso R).hom
  have hB : b' ≫ relativeToricToAffine R =
      ReesGrading.Construction.affineBlowupToSpec ((relativeAmpleMonomialIdeal R).map f) ≫ Spec.map (CommRingCat.ofHom f) := by
    dsimp only [b']
    rw [Category.assoc,relativeToricBlowupIso_toAffine]
    exact hb.w
  letI : Etale a := MorphismProperty.of_isPullback ha.flip (inferInstanceAs
    (Etale (Spec.map (CommRingCat.ofHom g) ≫ cubicRelativeFiniteAffineEmbedding R)))
  letI : Etale b := MorphismProperty.of_isPullback hb.flip hf
  letI : Etale b' := inferInstanceAs (Etale (b ≫ (relativeToricBlowupIso R).hom))
  refine relativeCubicStrictCenterSmooth certifiedRelativeFrameEquiv certifiedRelativeCenter
    certifiedRelativeFrameEquiv_origin D hD coefficients C₀ (F D j) j f g _ a b' ha hB hScalar hI ?_ ?_
    point hp₀ hp₁ (certifiedFrameEval q) ?_ x hx
  · rw [renamedNewton]
    exact hEq
  · intro k
    exact (hCharts j k).1
  · intro k y hy hG
    obtain ⟨i,_,hi⟩ := ((hCharts j k).2.1 q y hy hG).2
    exact ⟨i,hi⟩

#print axioms exists_certifiedStrictCenterSmooth

/-- The actual marked chart condition for a single choice of relative correction. -/
abbrev CertifiedStrictBoundaryCharts (C₀ : RelativeClosedCubic coefficients)
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) : Prop :=
  ∀ (q : CertifiedCubicPlaneParameter) (j : Fin 2) (x : Spec (.of ℂ) ⟶ strict D hD C₀),
      (x ≫ incl D hD C₀) ≫ (M D hD).toBase =
        Spec.map (CommRingCat.ofHom (certifiedFrameEval q)) ≫ cubicRelativeSection (certifiedRelativeCenter j) →
      ∃ (k : Fin 29) (Y : Scheme.{0}) (u : Y ⟶ strict D hD C₀)
        (v : Y ⟶ Spec (.of (hypersurfaceRing (relativeStrictPolynomial k (F D j)))))
        (y : Spec (.of ℂ) ⟶ Y) (χ : hypersurfaceRing (relativeStrictPolynomial k (F D j)) →+* ℂ)
        (c : Fin 5 → ℂ),
        let s := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
          certifiedRelativeFrameEquiv_origin D hD coefficients C₀
        let U := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
          certifiedRelativeFrameEquiv_origin D hD coefficients C₀
        let G := relativeStrictPolynomial k (F D j)
        Etale u ∧ Etale v ∧ y ≫ u = x ∧ y ≫ v = Spec.map (CommRingCat.ofHom χ) ∧
        u ≫ s = v ≫ relativeHypersurfaceStructure G ∧
        u ⁻¹ᵁ U = v ⁻¹ᵁ (hypersurfaceInAmbient G ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := R) k)) ∧
        χ.comp (Ideal.Quotient.mk (Ideal.span {G})) = (eval c).comp (MvPolynomial.map (certifiedFrameEval q)) ∧
        RelativeEtaleBoundaryCoordinates (certifiedFrameEval q) c G

/-- One choice of the two corrections gives the original relative
regular open a normal-crossing coordinate description at every point
above either section, with its genuine scheme-theoretic strict equation. -/
theorem exists_certifiedStrictCenter_normalCrossingPair (C₀ : RelativeClosedCubic coefficients) :
    ∃ (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      CertifiedStrictBoundaryCharts C₀ D hD := by
  choose D hLast hD hCharts using exists_certifiedRelativeStrictChartIdeal
  refine ⟨D,hD,?_⟩
  intro q j x hx
  obtain ⟨B,f,g,a,b,ha,hb,hf,hg,hI,hScalar,hEq,point,hp₀,hp₁⟩ := exists_certifiedRelativeCommonModification D hD j
  let b' := b ≫ (relativeToricBlowupIso R).hom
  have hB : b' ≫ relativeToricToAffine R =
      ReesGrading.Construction.affineBlowupToSpec ((relativeAmpleMonomialIdeal R).map f) ≫ Spec.map (CommRingCat.ofHom f) := by
    dsimp only [b']
    rw [Category.assoc,relativeToricBlowupIso_toAffine]
    exact hb.w
  let : Etale a := MorphismProperty.of_isPullback ha.flip (inferInstanceAs
    (Etale (Spec.map (CommRingCat.ofHom g) ≫ cubicRelativeFiniteAffineEmbedding R)))
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  let : Etale b' := inferInstanceAs (Etale (b ≫ (relativeToricBlowupIso R).hom))
  have hEq' : g (relativeFiniteDivisorEquation coefficients) = f (rename variableIndex (F D j)) := by
    rw [renamedNewton]
    exact hEq
  obtain ⟨k,Y,u,v,y,χ,hu,hv,hy,hv',hBase,hOpen,hχ,hOrigin⟩ :=
    exists_relativeCubicStrictCenterChart certifiedRelativeFrameEquiv certifiedRelativeCenter
      certifiedRelativeFrameEquiv_origin D hD coefficients C₀ (F D j) j f g _ a b' ha hB hScalar hI hEq'
        (fun k => (hCharts j k).1) point hp₀ hp₁ (certifiedFrameEval q) x hx
  obtain ⟨c,hRead,hc,hG⟩ := relativeNewtonPoint_coordinates (certifiedFrameEval q) k _ χ hχ hOrigin
  exact ⟨k,Y,u,v,y,χ,c,hu,hv,hy,hv',hBase,hOpen,hRead,((hCharts j k).2.1 q c hc hG).1⟩

#print axioms exists_certifiedStrictCenter_normalCrossingPair

end
end MumfordUpstream.CubicAmbientTopology
