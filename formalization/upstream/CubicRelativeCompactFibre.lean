import MumfordUpstream.CubicRelativeTwoCenterFibre
import MumfordUpstream.CubicComplexAmbientFibre

/-! The compact corrected modification has the actual two-center blowup as its complex fibre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
private abbrev P (R : Type) [CommRing R] := RelativeNewtonCoordinates R

def cubicComplexCorrectedModification
    (e : Fin 2 → P ℂ ≃ₐ[ℂ] P ℂ) (p : Fin 2 → Fin 5 → ℂ)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    OpenModification cubicAmbientScheme := by
  let : IsProper cubicAmbientToComplex := (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
  exact relativeTwoSectionModification witnessFiniteAffineEmbedding cubicAmbientToComplex (fun j => eval (p j))
    (fun j r => ⟨C r,eval_C r⟩) (fun j => cubicComplexSection_over (p j))
    (fun j => relativeFramedCenter (e j) (D j)) 90 (by decide)
    (fun j => relativeFramedCenter_bounds (e j) (p j) (he j) (D j) (hD j))

omit [Nontrivial R] in
private theorem specializedFrame_origin (f : R →ₐ[ℂ] ℂ)
    (e : P R ≃ₐ[R] P R) (e' : P ℂ ≃ₐ[ℂ] P ℂ) (p : Fin 5 → R)
    (he : (eval 0).comp e.toRingHom = eval p)
    (sp : (MvPolynomial.map f.toRingHom).comp e.toRingHom = e'.toRingHom.comp (MvPolynomial.map f.toRingHom)) :
    (eval 0).comp e'.toRingHom = eval (f ∘ p) := by
  have hf : Function.Surjective f := fun z => ⟨algebraMap ℂ R z,f.commutes z⟩
  let g := MvPolynomial.map (σ := Fin 5) f.toRingHom
  have h₀ : (eval (0 : Fin 5 → ℂ)).comp g = f.toRingHom.comp (eval (0 : Fin 5 → R)) := by
    have h := relativeEvaluation_map f.toRingHom (0 : Fin 5 → R)
    rwa [show f.toRingHom ∘ (0 : Fin 5 → R) = (0 : Fin 5 → ℂ) from funext fun _ => map_zero f.toRingHom] at h
  apply RingHom.ext
  intro z
  obtain ⟨y,rfl⟩ := map_surjective f.toRingHom hf z
  change eval (0 : Fin 5 → ℂ) (e' (g y)) = eval (f ∘ p) (g y)
  have hs : g (e y) = e' (g y) := RingHom.congr_fun sp y
  rw [← hs]
  have h := RingHom.congr_fun h₀ (e y)
  have h' := RingHom.congr_fun (relativeEvaluation_map f.toRingHom p) y
  change eval (0 : Fin 5 → ℂ) (g (e y)) = f (eval 0 (e y)) at h
  change eval (f ∘ p) (g y) = f (eval p y) at h'
  rw [h,h',show eval 0 (e y) = eval p y from RingHom.congr_fun he y]

omit [Nontrivial R] in
private theorem homogeneous_correction_specializes (f : R →ₐ[ℂ] ℂ)
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ∀ j i, ((D j i).map f.toRingHom).IsHomogeneous 2 := by
  intro j i u hu
  exact hD j i (MvPolynomial.mem_support_iff.mp (MvPolynomial.support_map_subset f.toRingHom (D j i)
    (MvPolynomial.mem_support_iff.mpr hu)))

/-- The entire proper modification, including its complement and both
exceptional fibres, specializes to the compact construction on the original complex ambient. -/
theorem cubicRelativeCorrectedModification_fibre (f : R →ₐ[ℂ] ℂ)
    (e : Fin 2 → P R ≃ₐ[R] P R) (e' : Fin 2 → P ℂ ≃ₐ[ℂ] P ℂ)
    (sp : ∀ j, (MvPolynomial.map f.toRingHom).comp (e j).toRingHom = (e' j).toRingHom.comp (MvPolynomial.map f.toRingHom))
    (p : Fin 2 → Fin 5 → R) (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : P R) (hOther : eval (p 1) x = 0) (hOwn : IsUnit (eval (p 0) x)) :
    let M := cubicRelativeCorrectedModification e p he D hD
    let N := cubicComplexCorrectedModification e' (fun j => f ∘ p j)
      (fun j => specializedFrame_origin f (e j) (e' j) (p j) (he j) (sp j))
      (fun j i => (D j i).map f.toRingHom) (homogeneous_correction_specializes f D hD)
    ∃ g : N.globalModel ⟶ M.globalModel,
      IsPullback g (N.toBase ≫ cubicAmbientToComplex) (M.toBase ≫ cubicRelativeAmbientProjection R)
        (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  intro M N
  let v := MvPolynomial.map (σ := Fin 5) f.toRingHom
  let a : N.baseOpen ⟶ M.baseOpen := by
    dsimp only [M,N,cubicRelativeCorrectedModification,cubicComplexCorrectedModification,relativeTwoSectionModification]
    exact Spec.map (CommRingCat.ofHom v)
  let β := cubicComplexAmbientFibre f
  let I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
  let I' := relativeFramedCenter (e' 0) (fun i => (D 0 i).map f.toRingHom) ⊓
    relativeFramedCenter (e' 1) (fun i => (D 1 i).map f.toRingHom)
  have hf : Function.Surjective f.toRingHom := fun z => ⟨algebraMap ℂ R z,f.commutes z⟩
  have hI : I.map v = I' := relativeTwoCenter_specializes f.toRingHom hf e e' sp p he D hD x hOther hOwn
  have hAffine : IsPullback (ReesMap.Construction.affineBlowupMap I v)
      (ReesGrading.Construction.affineBlowupToSpec (I.map v)) (ReesGrading.Construction.affineBlowupToSpec I)
      (Spec.map (CommRingCat.ofHom v)) :=
    relativeTwoCenter_affineBlowup_fibre f.toRingHom hf e p he D hD x hOther hOwn
  have hl : ∃ l : N.localModel ⟶ M.localModel, IsPullback l N.localMap M.localMap a := by
    dsimp only [M,N,cubicRelativeCorrectedModification,cubicComplexCorrectedModification,relativeTwoSectionModification,a]
    change ∃ l : ReesGrading.Construction.affineBlowup I' ⟶ ReesGrading.Construction.affineBlowup I,
      IsPullback l (ReesGrading.Construction.affineBlowupToSpec I') (ReesGrading.Construction.affineBlowupToSpec I)
        (Spec.map (CommRingCat.ofHom v))
    rw [← hI]
    exact ⟨_,hAffine⟩
  obtain ⟨l,hl⟩ := hl
  have hU : N.outside = β ⁻¹ᵁ M.outside := by
    ext y
    dsimp only [M,N,cubicRelativeCorrectedModification,cubicComplexCorrectedModification,relativeTwoSectionModification]
    change y ∉ Set.range (cubicComplexSection (f ∘ p 0)) ∪ Set.range (cubicComplexSection (f ∘ p 1)) ↔
      β y ∉ Set.range (cubicRelativeSection (p 0)) ∪ Set.range (cubicRelativeSection (p 1))
    rw [OpenModification.section_range_of_cartesian (cubicComplexAmbientFibre_section f (p 0)),
      OpenModification.section_range_of_cartesian (cubicComplexAmbientFibre_section f (p 1))]
    rfl
  have ha : a ≫ M.baseInclusion = N.baseInclusion ≫ β := by
    dsimp only [a,M,N,cubicRelativeCorrectedModification,cubicComplexCorrectedModification,relativeTwoSectionModification]
    exact cubicComplexAmbientFibre_affine f
  obtain ⟨g,hg⟩ := OpenModification.exists_cartesian_of_local_fibre β M N a l ha hl hU
  exact ⟨g,hg.paste_vert (cubicComplexAmbientFibre_isPullback f)⟩

#print axioms cubicRelativeCorrectedModification_fibre

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
