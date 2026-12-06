import MumfordUpstream.CertifiedStrictLineProducts
import MumfordUpstream.CubicCertifiedMovingSmooth

/-! Marked comparison for the actual family from scalar integrality and the certified Jacobian loci. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient MumfordUpstream.RelativeBoundaryCoordinates
open MumfordUpstream.StratifiedProductFiber
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "R" => CertifiedFrameRing
private abbrev A := framedCoefficients.map frameToCertified
private abbrev e := certifiedRelativeFrameEquiv
private abbrev p := certifiedRelativeCenter
private abbrev he := certifiedRelativeFrameEquiv_origin

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (C₀ : RelativeClosedCubic A) (d : Polynomial ℂ) (α : R →ₐ[ℂ] Localization.Away d)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev X := strictTransformScheme (M D hD).toBase C₀.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure e p he D hD A C₀
private abbrev V := relativeCubicStrictRegularOpen e p he D hD A C₀
private abbrev W := relativeLineFamily d (f D hD C₀) α
private abbrev q := relativeLineFamilyProjection d (f D hD C₀) α
private abbrev U := pullback.fst (f D hD C₀) (Spec.map (CommRingCat.ofHom α.toRingHom)) ⁻¹ᵁ V D hD C₀
private abbrev L := Localization.Away d
private abbrev sp {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] (f : A₁ →+* A₂) := Spec.map (CommRingCat.ofHom f)

/-- The local product, for the chosen quadratic corrections and original
embedding, follows from scalar regularity and scalar integrality. -/
theorem exists_certifiedStrictLineProduct_of_evaluations
    (hd : d ≠ 0) (hChart : CertifiedStrictBoundaryCharts C₀ D hD)
    (hEval : ∀ t : ℂ, ∀ ht : d.eval t ≠ 0,
      ∃ a : CertifiedCubicPlaneParameter, (polynomialOpenEvalComplex d t ht).comp α = certifiedFrameEvalAlg a ∧
        cubicProjectiveJacobianLocus (coefficients a.val.rows a.val.2) ⊆
          Set.range (movingSectionAmbientPoint a.val.rows a.val.2))
    (hFibres : ∀ t : ℂ, ∀ ht : d.eval t ≠ 0,
      IsIntegral (pullback (q D hD C₀ d α).left (sp (polynomialOpenEvalComplex d t ht).toRingHom)))
    (n : ℕ) (i : X D hD C₀ ⟶ pullback (projectiveSpaceToBase n) (affineSchemeOver ℂ R).hom)
    [IsClosedImmersion i] (hi : i ≫ pullback.snd _ _ = f D hD C₀) (s : ℂ) (hs : s ∈ principalLineWindow d) :
    ∃ T : Opens ℂ, s ∈ T ∧ T ≤ principalLineWindow d ∧ ContractibleSpace T ∧
      Nonempty (StratifiedProductChart (principalLinePointMap d (q D hD C₀ d α))
        (markedOpenPoints (U D hD C₀ d α)) s T) := by
  let L := Localization.Away d
  let g := sp α.toRingHom
  let b := (affineSchemeOver ℂ L).hom
  let k := pullback.snd (f D hD C₀) g
  let : Smooth b := principalLine_smooth d
  have hk : Smooth k := by
    refine certifiedStrictMovingSmooth_of_baseChange C₀ D hD hChart g b ?_
    intro y hy
    obtain ⟨t,ht,rfl⟩ := polynomialLinePoint_eq d y hy
    obtain ⟨a,ha,hJac⟩ := hEval t ht
    refine ⟨a,?_,hJac⟩
    change sp (polynomialOpenEvalComplex d t ht).toRingHom ≫ sp α.toRingHom = sp (certifiedFrameEval a)
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun r : R →ₐ[ℂ] ℂ => sp r.toRingHom) ha
  let : Smooth k := hk
  let : Smooth (q D hD C₀ d α).left := hk
  let : Smooth (W D hD C₀ d α).hom := inferInstanceAs (Smooth (k ≫ b))
  let : IsIntegral (W D hD C₀ d α).left := smoothPrincipalLineFamily_isIntegral_of_evaluations d hd k hFibres
  let m := M D hD
  let j := strictTransformInclusion m.toBase C₀.inclusion m.outside
  let : IsProper m.toBase := certifiedRelativeCorrectedModification_proper D hD
  let : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (strictTransformInclusion m.toBase C₀.inclusion m.outside))
  let : IsProper (f D hD C₀) := inferInstanceAs (IsProper (j ≫ m.toBase ≫ cubicRelativeAmbientProjection R))
  let : IsProper k := inferInstanceAs (IsProper (pullback.snd (f D hD C₀) g))
  let : IsSeparated (W D hD C₀ d α).hom := inferInstanceAs (IsSeparated (k ≫ b))
  refine exists_certifiedStrictLineProduct D hD C₀ d α hChart (fun t ht => ?_) n i hi s hs
  obtain ⟨a,ha,_⟩ := hEval t ht
  exact ⟨a,ha⟩

#print axioms exists_certifiedStrictLineProduct_of_evaluations

end
end MumfordUpstream.CubicAmbientTopology
