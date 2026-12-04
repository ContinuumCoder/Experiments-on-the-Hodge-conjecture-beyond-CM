import MumfordUpstream.CubicWitnessCenterSeparation
import MumfordUpstream.CubicAlgebraicFormsModel
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedGlobalCenter

/-! The two finite-order centers extend to a single closed subscheme
of the original compact cubic ambient space. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

def witnessAmbientBaseCover : cubicAmbientScheme.OpenCover where
  I₀ := Bool
  X _ := affineBaseModel
  f := chartImmersion
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun b => inferInstance⟩
    have h : x ∈ finiteOpen ⊔ infinityOpen := baseOpens_cover.ge (Set.mem_univ x)
    rcases h with ⟨p,hp⟩ | ⟨p,hp⟩
    · exact ⟨false,p,hp⟩
    · exact ⟨true,p,hp⟩

instance cubicAmbientToComplex_locallyOfFiniteType : LocallyOfFiniteType cubicAmbientToComplex := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (f := cubicAmbientToComplex) witnessAmbientBaseCover).mpr
  intro b
  change Bool at b
  have he : chartImmersion b ≫ cubicAmbientToComplex = affineStructure := (affineModelEmbedding b).w
  change LocallyOfFiniteType (chartImmersion b ≫ cubicAmbientToComplex)
  rw [he]
  letI : LocallyOfFiniteType (projectiveStructure chartBase) :=
    MvPolynomialClosure.MvPolynomial.homogeneousProjπ_locallyOfFiniteType
  letI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* chartBase))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap ℂ chartBase).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  unfold affineStructure
  infer_instance

instance cubicAmbientScheme_jacobson : JacobsonSpace cubicAmbientScheme :=
  LocallyOfFiniteType.jacobsonSpace cubicAmbientToComplex

private theorem actualFramedPointEval_surjective (j : Fin 2) :
    Function.Surjective (eval (actualFramedCenter (witnessRows ℂ) 8 j)) :=
  fun c => ⟨C c,eval_C c⟩

private instance actualFramedPointEval_maximal (j : Fin 2) :
    (RingHom.ker (eval (actualFramedCenter (witnessRows ℂ) 8 j))).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (actualFramedPointEval_surjective j)

def witnessFinitePoint (j : Fin 2) : Spec (CommRingCat.of NewtonAmbientRing) :=
  ⟨RingHom.ker (eval (actualFramedCenter (witnessRows ℂ) 8 j)),inferInstance⟩

theorem witnessFinitePoint_maximal (j : Fin 2) : (witnessFinitePoint j).asIdeal.IsMaximal :=
  actualFramedPointEval_maximal j

def witnessCompactPoints : Set cubicAmbientScheme :=
  Set.range (fun j : Fin 2 => witnessFiniteAffineEmbedding (witnessFinitePoint j))

theorem witnessCompactPoints_closed : IsClosed witnessCompactPoints := by
  have h (j : Fin 2) : IsClosed ({witnessFiniteAffineEmbedding (witnessFinitePoint j)} : Set cubicAmbientScheme) := by
    have hJ : IsClosed ({witnessFinitePoint j} : Set (Spec (CommRingCat.of NewtonAmbientRing))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (witnessFinitePoint_maximal j)
    exact witnessFiniteAffineEmbedding.closePoints_subset_preimage_closedPoints hJ
  have hSet : witnessCompactPoints =
      {witnessFiniteAffineEmbedding (witnessFinitePoint 0)} ∪ {witnessFiniteAffineEmbedding (witnessFinitePoint 1)} := by
    ext x
    change (∃ j, witnessFiniteAffineEmbedding (witnessFinitePoint j) = x) ↔ _
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hx
      simp only [Set.mem_union,Set.mem_singleton_iff] at hx
      exact hx.elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
  exact hSet.symm ▸ (h 0).union (h 1)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)

abbrev witnessAffineCenterScheme := Spec (CommRingCat.of
  (NewtonAmbientRing ⧸ witnessAffineCenterUnion h₀ h₁ hA hdet D))

def witnessAffineCenterImmersion :
    witnessAffineCenterScheme h₀ h₁ hA hdet D ⟶ Spec (CommRingCat.of NewtonAmbientRing) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (witnessAffineCenterUnion h₀ h₁ hA hdet D)))

instance witnessAffineCenterImmersion_closedImmersion :
    IsClosedImmersion (witnessAffineCenterImmersion h₀ h₁ hA hdet D) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def witnessCompactCenterImmersion : witnessAffineCenterScheme h₀ h₁ hA hdet D ⟶ cubicAmbientScheme :=
  witnessAffineCenterImmersion h₀ h₁ hA hdet D ≫ witnessFiniteAffineEmbedding

private theorem witnessAffineCenterImmersion_point (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : witnessAffineCenterScheme h₀ h₁ hA hdet D) :
    ∃ j, witnessAffineCenterImmersion h₀ h₁ hA hdet D x = witnessFinitePoint j := by
  let y := witnessAffineCenterImmersion h₀ h₁ hA hdet D x
  have hy : witnessAffineCenterUnion h₀ h₁ hA hdet D ≤ y.asIdeal := by
    intro r hr
    change Ideal.Quotient.mk (witnessAffineCenterUnion h₀ h₁ hA hdet D) r ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact x.asIdeal.zero_mem
  have hEq (j : Fin 2) (hI : witnessAffineCenter h₀ h₁ hA hdet j (D j) ≤ y.asIdeal) :
      y = witnessFinitePoint j := by
    have h := Ideal.radical_mono hI
    rw [witnessAffineCenter_radical h₀ h₁ hA hdet j (D j) (hD j),y.isPrime.radical] at h
    apply PrimeSpectrum.ext
    exact (Ideal.IsMaximal.eq_of_le (witnessFinitePoint_maximal j) y.isPrime.ne_top h).symm
  rcases y.isPrime.inf_le.mp hy with h | h
  · exact ⟨0,hEq 0 h⟩
  · exact ⟨1,hEq 1 h⟩

theorem witnessCompactCenterImmersion_closed (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    IsClosedImmersion (witnessCompactCenterImmersion h₀ h₁ hA hdet D) := by
  apply SupportedGlobalCenter.Construction.supported_center_composite_isClosedImmersion
    (witnessAffineCenterImmersion h₀ h₁ hA hdet D) witnessFiniteAffineEmbedding
    witnessCompactPoints witnessCompactPoints_closed
  · rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := witnessAffineCenterImmersion_point h₀ h₁ hA hdet D hD x
    exact ⟨j,congrArg witnessFiniteAffineEmbedding hj.symm⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨witnessFinitePoint j,rfl⟩

#print axioms witnessCompactPoints_closed
#print axioms witnessCompactCenterImmersion_closed

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
