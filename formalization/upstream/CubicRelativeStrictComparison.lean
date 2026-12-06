import MumfordUpstream.CubicRelativeStrictReesChart
import MumfordUpstream.CubicRelativeExceptionalOpen

/-! The exact relative strict equation reads the same ideal as the compact strict transform on common flat charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open MumfordUpstream.CubicAmbientTopology
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]
private abbrev P := RelativeNewtonCoordinates R
private abbrev SpecMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

private theorem principal_ideal_comap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    (hypersurfaceInAmbient x).ker.comap (SpecMap f) = (hypersurfaceInAmbient (f x)).ker := by
  let : Algebra A B := f.toAlgebra
  have h := Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap (S := B) (Ideal.span ({x} : Set A))
  have hI : (Ideal.span ({x} : Set A)).map f = Ideal.span {f x} := by rw [Ideal.map_span,Set.image_singleton]
  change _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((Ideal.span ({x} : Set A)).map f)))).ker at h
  rw [hI] at h
  exact h

private theorem baseMap_rename {A : Type} [CommRing A] (k : Fin 29) (F : MvPolynomial NewtonVariable A) :
    relativeToricBaseMap k (rename variableIndex F) = relativeToricMap k F := by
  have h : (relativeToricBaseMap (A := A) k).comp (rename variableIndex) = relativeToricMap k := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,rename_X,relativeToricBaseMap,relativeToricMap,aeval_X]
    rfl
  exact DFunLike.congr_fun h F

private theorem preimage_centerComplement {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (φ : A →+* B) :
    (SpecMap φ) ⁻¹ᵁ affineCenterComplement I = affineCenterComplement (I.map φ) := by
  ext y
  change (¬ I ≤ y.asIdeal.comap φ) ↔ ¬ I.map φ ≤ y.asIdeal
  rw [Ideal.map_le_iff_le_comap]

/-- Compatibility of the thickened centers and total equations on the
common base yields compatibility of their strict image ideals. -/
theorem relativeCubicStrictComparison_commonChart [IsNoetherianRing R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (A : CubicCoefficients R) (C : RelativeClosedCubic A)
    (a : ↥(relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1))) (k : Fin 29)
    (F : MvPolynomial NewtonVariable R) {B S : Type} [CommRing B] [CommRing S]
    (f g : P (R := R) →+* B) (π : B →+* S)
    (u : relativeCubicReesRing e D a →+* S) (v : P (R := R) →+* S)
    [Flat (SpecMap u)] [Flat (SpecMap v)]
    (hCenter : (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map g = (relativeAmpleMonomialIdeal R).map f)
    (hP : g (relativeFiniteDivisorEquation A) = f (rename variableIndex F))
    (hU : u.comp (relativeCubicReesConstants e D a) = π.comp g)
    (hV : v.comp (relativeToricBaseMap (A := R) k).toRingHom = π.comp f) :
    let m := cubicRelativeCorrectedModification e p he D hD
    (strictTransformInclusion m.toBase C.inclusion m.outside).ker.comap
      (SpecMap u ≫ relativeCubicReesChart e p he D hD a) =
      (hypersurfaceOpenInAmbient (relativeToricMap k F) (relativeExceptionalBoundaryEquation (A := R) k)).ker.comap (SpecMap v) := by
  dsimp only
  let I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
  let J := relativeAmpleMonomialIdeal R
  let b := relativeCubicReesConstants e D a
  let t := relativeCubicReesBoundary e D a
  let s := relativeExceptionalBoundaryEquation (A := R) k
  let c := (relativeToricBaseMap (A := R) k).toRingHom
  let n₀ := b (relativeFiniteDivisorEquation A)
  let n₁ := relativeToricMap k F
  have heq : u n₀ = v n₁ := by
    change u (b (relativeFiniteDivisorEquation A)) = v (relativeToricMap k F)
    rw [← baseMap_rename]
    change (u.comp b) (relativeFiniteDivisorEquation A) = (v.comp c) (rename variableIndex F)
    rw [hU,hV]
    exact congrArg π hP
  have hOpen₀ : (SpecMap b) ⁻¹ᵁ affineCenterComplement I = PrimeSpectrum.basicOpen t := by
    ext x
    change (¬ I ≤ x.asIdeal.comap b) ↔ t ∉ x.asIdeal
    rw [← Ideal.map_le_iff_le_comap,ExceptionalIdeal.Construction.blowupChart_extendedIdeal,Ideal.span_singleton_le_iff_mem]
  have hOpen₁ : (SpecMap c) ⁻¹ᵁ affineCenterComplement J = PrimeSpectrum.basicOpen s := relativeToricPreimage_centerComplement k
  have hMapped : I.map (π.comp g) = J.map (π.comp f) := by
    rw [← Ideal.map_map,← Ideal.map_map,hCenter]
  have hOpen : (SpecMap u) ⁻¹ᵁ PrimeSpectrum.basicOpen t = (SpecMap v) ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
    rw [← hOpen₀,← hOpen₁,← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,
      ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,hU,hV,
      preimage_centerComplement,preimage_centerComplement,hMapped]
  let q₀ := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {n₀}))
  let q₁ := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {n₁}))
  let : IsClosedImmersion (Spec.map q₀) := IsClosedImmersion.spec_of_surjective q₀ Ideal.Quotient.mk_surjective
  let : IsClosedImmersion (Spec.map q₁) := IsClosedImmersion.spec_of_surjective q₁ Ideal.Quotient.mk_surjective
  have hIdeal : (Spec.map q₀).ker.comap (SpecMap u) = (Spec.map q₁).ker.comap (SpecMap v) := by
    change (hypersurfaceInAmbient n₀).ker.comap (SpecMap u) = (hypersurfaceInAmbient n₁).ker.comap (SpecMap v)
    rw [principal_ideal_comap u,principal_ideal_comap v,heq]
  rw [Scheme.IdealSheafData.comap_comp,relativeCubicReesStrict_kernel]
  exact affineLocalizationKernel_same q₀ q₁ (CommRingCat.ofHom u) (CommRingCat.ofHom v) t s hIdeal hOpen

#print axioms relativeCubicStrictComparison_commonChart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
