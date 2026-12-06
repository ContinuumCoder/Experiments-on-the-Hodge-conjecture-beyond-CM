import MumfordUpstream.CubicCertifiedStrictCenters
import MumfordUpstream.CubicRelativeOriginalSmoothPoint
import MumfordUpstream.CubicWitnessOutsideRegularPoint
import MumfordUpstream.StrictTransformOutsideSmooth
import MumfordUpstream.RelativeSectionPoint
import MumfordUpstream.RelativeSmoothFromComplexPoints
import MumfordUpstream.ProperSimultaneousSmoothOpen

/-! The proper relative strict cubic family is smooth on a base neighborhood of the specified witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicRelativePurity
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

local notation "R" => CertifiedFrameRing

def witnessCertifiedParameter : CertifiedCubicPlaneParameter :=
  ⟨cubicWitnessPlaneParameter,cubicWitnessPlaneParameter_mem_certified⟩

private abbrev η := certifiedFrameEvalAlg witnessCertifiedParameter
private abbrev ηSpec := Spec.map (CommRingCat.ofHom η.toRingHom)
private abbrev A := framedCoefficients.map frameToCertified

private theorem witnessCertifiedCoefficients : A.map η.toRingHom = witnessCoefficients := by
  have h : (fun a : FrameChart => η (frameToCertified a)) = certifiedFramePoint witnessCertifiedParameter :=
    funext (certifiedFrameEval_frameToCertified witnessCertifiedParameter)
  change framedCoefficients.map (fun a : FrameChart => η (frameToCertified a)) = witnessCoefficients
  rw [h,(certifiedFramePoint_geometry witnessCertifiedParameter 0).1]
  change coefficients (witnessRows ℂ) 8 = witnessCoefficients
  norm_num [witnessCoefficients,coefficients,witnessRows,uCoefficients,vCoefficients,a6Coefficients,jCoefficients]

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

private theorem witnessCertifiedSection_range (j : Fin 2) :
    cubicComplexSection (η ∘ certifiedRelativeCenter j) (IsLocalRing.closedPoint ℂ) =
      witnessFiniteAffineEmbedding (witnessFinitePoint j) := by
  rw [show η ∘ certifiedRelativeCenter j = actualFramedCenter (witnessRows ℂ) 8 j from
    certifiedRelativeCenter_specializes witnessCertifiedParameter j]
  unfold cubicComplexSection
  apply congrArg witnessFiniteAffineEmbedding
  apply PrimeSpectrum.ext
  change Ideal.comap (eval (actualFramedCenter (witnessRows ℂ) 8 j)) (IsLocalRing.maximalIdeal ℂ) =
    RingHom.ker (eval (actualFramedCenter (witnessRows ℂ) 8 j))
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

private theorem relativeOriginal_witnessRegular (C₀ : RelativeClosedCubic A)
    (r : Spec (.of ℂ) ⟶ C₀.scheme) (hr : r ≫ relativeOriginalCubicStructure C₀ = ηSpec)
    (hOut : ∀ j : Fin 2, (r ≫ C₀.inclusion) (IsLocalRing.closedPoint ℂ) ∉ Set.range (cubicRelativeSection (certifiedRelativeCenter j))) :
    r (IsLocalRing.closedPoint ℂ) ∈ (relativeOriginalCubicStructure C₀).smoothLocus := by
  let E := cubicComplexAmbientFibre η
  obtain ⟨ι,H⟩ := cubicRelativeDivisor_fibre η C₀
  let d := cubicDivisorToAmbient (A.map η.toRingHom)
  let p := cubicRelativeAmbientProjection R
  have H₀ := cubicComplexAmbientFibre_isPullback η
  have H₁ := H.paste_vert H₀
  let r₀ := H₁.lift r (𝟙 (Spec (.of ℂ))) (by simpa only [Category.id_comp,relativeOriginalCubicStructure] using hr)
  have hr₀ : r₀ ≫ ι = r := H₁.lift_fst _ _ _
  have hBase : r₀ ≫ d ≫ cubicAmbientToComplex = 𝟙 _ := H₁.lift_snd _ _ _
  have hE : (r₀ ≫ d) ≫ E = r ≫ C₀.inclusion := by
    rw [Category.assoc,← H.w,← Category.assoc,hr₀]
  have hC : (r₀ ≫ d) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints := by
    rintro ⟨j,hj⟩
    apply hOut j
    have hsec := (cubicComplexAmbientFibre_section η (certifiedRelativeCenter j)).w
    refine ⟨ηSpec (IsLocalRing.closedPoint ℂ),?_⟩
    change (ηSpec ≫ cubicRelativeSection (certifiedRelativeCenter j)) (IsLocalRing.closedPoint ℂ) =
      (r ≫ C₀.inclusion) (IsLocalRing.closedPoint ℂ)
    rw [hsec,← hE]
    change E (cubicComplexSection (η ∘ certifiedRelativeCenter j) (IsLocalRing.closedPoint ℂ)) =
      E ((r₀ ≫ d) (IsLocalRing.closedPoint ℂ))
    exact congrArg E ((witnessCertifiedSection_range j).trans hj)
  have hOrig := witnessOriginalPoint_analytic_regular
  rw [← witnessCertifiedCoefficients] at hOrig
  obtain ⟨z,hz,hReg,hZ⟩ := hOrig r₀ ((Category.assoc _ _ _).trans hBase) hC
  exact relativeOriginalCubic_smooth_at_regular_point C₀ η r hz hReg
    (hE.symm.trans (congrArg (· ≫ E) hZ))

private abbrev M (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :=
  certifiedRelativeCorrectedModification D hD

private abbrev s (C₀ : RelativeClosedCubic A) (D : Fin 2 → Fin 4 → BranchPolynomial R)
    (hD : ∀ j i, (D j i).IsHomogeneous 2) := relativeCubicStrictStructure certifiedRelativeFrameEquiv
  certifiedRelativeCenter certifiedRelativeFrameEquiv_origin D hD A C₀

/-- The strict family of the original compact cubics is smooth near the
marked witness in the actual algebraic parameter scheme. -/
theorem exists_certifiedWitnessSmoothFamily :
    ∃ (C₀ : RelativeClosedCubic A) (D : Fin 2 → Fin 4 → BranchPolynomial R)
      (hD : ∀ j i, (D j i).IsHomogeneous 2) (U : (Spec (.of R)).Opens),
      ηSpec (IsLocalRing.closedPoint ℂ) ∈ U ∧ Smooth ((s C₀ D hD) ∣_ U) := by
  obtain ⟨C₀⟩ := exists_relativeClosedCubic A
  obtain ⟨D,hD,hCenter⟩ := exists_certifiedStrictCenterSmooth C₀
  let m := M D hD
  let d := strictTransformInclusion m.toBase C₀.inclusion m.outside
  let f := s C₀ D hD
  let p := cubicRelativeAmbientProjection R
  have hf : f = d ≫ m.toBase ≫ p := rfl
  let : IsClosedImmersion C₀.inclusion := C₀.closed
  let : IsProper m.toBase := certifiedRelativeCorrectedModification_proper D hD
  let : IsProper f := hf.symm ▸ inferInstanceAs (IsProper (d ≫ m.toBase ≫ p))
  let u := pullback.fst m.toBase C₀.inclusion
  let : IsLocallyNoetherian (cubicRelativeAmbient R) := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let : IsClosedImmersion u := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase C₀.inclusion))
  let : IsLocallyNoetherian (pullback m.toBase C₀.inclusion) := LocallyOfFiniteType.isLocallyNoetherian u
  let : QuasiCompact (strictTransformParameter m.toBase C₀.inclusion m.outside) := inferInstanceAs
    (QuasiCompact ((strictTransformOffOpen m.toBase C₀.inclusion m.outside).ι ≫ u))
  have h (x : Spec (.of ℂ) ⟶ strictTransformScheme m.toBase C₀.inclusion m.outside) (hx : x ≫ f = ηSpec) :
      x (IsLocalRing.closedPoint ℂ) ∈ f.smoothLocus := by
    let v := (x ≫ d) ≫ m.toBase
    let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
    have hv : v ≫ p = ηSpec := by simpa only [v,Category.assoc,hf] using hx
    have hOutside : (m.outside : Set (cubicRelativeAmbient R)) =
        (Set.range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
          Set.range (cubicRelativeSection (certifiedRelativeCenter 1)))ᶜ :=
      cubicRelativeCorrectedModification_outside_carrier certifiedRelativeFrameEquiv certifiedRelativeCenter
        certifiedRelativeFrameEquiv_origin D hD
    by_cases hO : v cp ∈ m.outside
    · obtain ⟨r,hr,hEq⟩ := strictTransformSmoothLocus_outside m C₀.inclusion p x hO
      have hr' : r ≫ relativeOriginalCubicStructure C₀ = ηSpec :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hr).trans hv)
      have hN (j : Fin 2) : (r ≫ C₀.inclusion) cp ∉ Set.range (cubicRelativeSection (certifiedRelativeCenter j)) := by
        rw [hr]
        have hZ : v cp ∈ (m.outside : Set (cubicRelativeAmbient R)) := hO
        rw [hOutside] at hZ
        fin_cases j
        · exact fun h₀ => hZ (Or.inl h₀)
        · exact fun h₁ => hZ (Or.inr h₁)
      exact hEq.mpr (relativeOriginal_witnessRegular C₀ r hr' hN)
    · have hZ : v cp ∉ (m.outside : Set (cubicRelativeAmbient R)) := hO
      rw [hOutside,Set.mem_compl_iff,not_not] at hZ
      have hSec (j : Fin 2) (hj : v cp ∈ Set.range (cubicRelativeSection (certifiedRelativeCenter j))) :
          x cp ∈ f.smoothLocus := by
        have e := cubicRelativeSection_point (certifiedRelativeCenter j) v hj
        rw [hv] at e
        exact hCenter witnessCertifiedParameter j x e
      exact hZ.elim (hSec 0) (hSec 1)
  have hAll := fibre_mem_relativeSmoothLocus_of_closedPoints f ηSpec h
  let fs : Unit → (strictTransformScheme m.toBase C₀.inclusion m.outside ⟶ Spec (.of R)) := fun _ => f
  let : ∀ a : Unit, IsProper (fs a) := fun _ => inferInstanceAs (IsProper f)
  let : ∀ a : Unit, LocallyOfFinitePresentation (fs a) := fun _ => inferInstanceAs (LocallyOfFinitePresentation f)
  obtain ⟨U,_,hU,hS⟩ := exists_simultaneous_smooth_open fs (fun _ => hAll) ⊤ (TopologicalSpace.Opens.mem_top _)
  exact ⟨C₀,D,hD,U,hU,hS ()⟩

#print axioms exists_certifiedWitnessSmoothFamily

end
end MumfordUpstream.CubicAmbientTopology
