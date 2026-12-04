import MumfordUpstream.CubicWitnessStrictIntegral
import MumfordUpstream.CubicWitnessStrictNewtonLocal

/-! The compact modified ambient scheme is smooth. The polynomial Newton
charts apply around the whole exceptional fibre over each marked point. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicBaseProjection
open CubicCompactPivotChart
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem ambientPivotChart_range (b : Bool) (p : Fin 5) :
    (ambientPivotChart b p).opensRange = chartImmersion b ''ᵁ
      MvPolynomialClosure.MvPolynomial.coordinateOpen (R := chartBase) p := by
  unfold ambientPivotChart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]

theorem cubicAmbientToComplex_smooth : Smooth cubicAmbientToComplex := by
  let S : cubicAmbientScheme.OpenCover := Scheme.Cover.mkOfCovers (Bool × Fin 5)
    (fun j => Spec (.of (PivotRing j.2))) (fun j => ambientPivotChart j.1 j.2) (fun x => by
      obtain ⟨b,y,rfl⟩ := witnessAmbientBaseCover.exists_eq x
      have hCover := TopologicalSpace.IsOpenCover.mk
        (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := chartBase) (σ := Fin 5))
      obtain ⟨p,hp⟩ := hCover.exists_mem y
      refine ⟨(b,p),?_⟩
      change chartImmersion b y ∈ (ambientPivotChart b p).opensRange
      rw [ambientPivotChart_range]
      exact ⟨y,hp,rfl⟩) (fun _ => inferInstance)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (f := cubicAmbientToComplex) S).mpr
  intro j
  change Smooth (ambientPivotChart j.1 j.2 ≫ cubicAmbientToComplex)
  rw [cubicAmbient_structure_eq, ambientPivotChart_over]
  let e := pivotFlatten j.2
  let E := e.toRingEquiv.toCommRingCatIso
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (PivotIndex j.2) ℂ)))
  have h : Spec.map (CommRingCat.ofHom (algebraMap ℂ (PivotRing j.2))) = Spec.map E.hom ≫ g := by
    unfold g
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact (e.commutes z).symm
  let : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  rw [h]
  infer_instance

private abbrev ν := witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))

theorem witnessNewtonStructure_smooth : Smooth ν := by
  let S : witnessNewtonScheme.OpenCover := Scheme.Cover.mkOfCovers (Fin 29)
    (fun _ => Spec (.of (MvPolynomial (Fin 5) ℂ))) witnessNewtonPolynomialChart (fun x => by
      obtain ⟨k,hk⟩ := polynomialNewtonChart_covers x
      exact ⟨k,hk⟩) (fun _ => inferInstance)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (f := ν) S).mpr
  intro j
  change Smooth (witnessNewtonPolynomialChart j ≫ ν)
  rw [← Category.assoc, witnessNewtonPolynomialChart_structure]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
abbrev witnessModificationStructure := (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex
private abbrev μ := witnessModificationStructure h₀ h₁ hA hdet D hD

theorem witnessModificationStructure_smooth : Smooth (μ h₀ h₁ hA hdet D hD) := by
  let m := M h₀ h₁ hA hdet D hD
  let s := μ h₀ h₁ hA hdet D hD
  let : Smooth cubicAmbientToComplex := cubicAmbientToComplex_smooth
  let : Smooth ν := witnessNewtonStructure_smooth
  let : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (m.toBase ≫ cubicAmbientToComplex))
  let : LocallyOfFinitePresentation s := (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s)).mpr inferInstance
  apply smooth_of_closedPoint_smoothLocus
  intro w hw
  let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  by_cases hc : (w ≫ m.toBase) cp ∈ witnessCompactPoints
  · obtain ⟨j,hj⟩ := hc
    have hx : w ≫ m.toBase = Spec.map (CommRingCat.ofHom
        (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessFiniteAffineEmbedding := by
      apply witnessCompactCenter_specPoint_eq j
      · exact Category.assoc w m.toBase cubicAmbientToComplex |>.trans hw
      · exact hj.symm
    obtain ⟨d,a,b,ha,hb,hf,hg,_,p,hp₀,hp₁⟩ :=
      witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
    let gMap : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of
        (WitnessCommonCenterRing h₀ h₁ hA hdet D j d) :=
      CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)
    let : Etale (Spec.map gMap) := hg
    have hG : Etale (Spec.map gMap ≫ witnessFiniteAffineEmbedding) := inferInstance
    let : Etale a := MorphismProperty.of_isPullback ha.flip hG
    let : Etale b := MorphismProperty.of_isPullback hb.flip hf
    obtain ⟨y,hy,_,_⟩ := witnessCommonNewton_liftComplexFibre h₀ h₁ hA hdet D hD j d
      a b _ ha hb.w p hp₀ hp₁ w hx
    let c := Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
    have hBase : a ≫ s = b ≫ ν := by
      change a ≫ m.toBase ≫ cubicAmbientToComplex = b ≫ witnessNewtonToAmbient ≫ c
      rw [← Category.assoc a, ha.w, Category.assoc, Category.assoc, witnessCommonBaseStructure_eq h₀ h₁ hA hdet D j d]
      simpa only [Category.assoc] using congrArg (· ≫ c) hb.w.symm
    let : Smooth (a ≫ s) := hBase.symm ▸ inferInstanceAs (Smooth (b ≫ ν))
    have hY : y cp ∈ (a ≫ s).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [← EtaleSmoothLocus.preimage_smoothLocus_eq a s] at hY
    change (y ≫ a) cp ∈ s.smoothLocus at hY
    rwa [hy] at hY
  · have hRange : w cp ∈ m.outsideInclusion.opensRange := by
      rw [← m.outsideInclusion_preimage, m.outside.opensRange_ι]
      exact hc
    obtain ⟨y,hy⟩ := hRange
    let a := m.outsideInclusion
    have hBase : a ≫ s = m.outside.ι ≫ cubicAmbientToComplex := by
      rw [← Category.assoc, m.modelInclusion_toBase true]
      rfl
    let : Smooth (a ≫ s) := hBase.symm ▸ inferInstanceAs (Smooth (m.outside.ι ≫ cubicAmbientToComplex))
    have hY : y ∈ (a ≫ s).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at hY
    change m.outsideInclusion y ∈ s.smoothLocus at hY
    rwa [hy] at hY

#print axioms cubicAmbientToComplex_smooth
#print axioms witnessNewtonStructure_smooth
#print axioms witnessModificationStructure_smooth

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
