import MumfordUpstream.AffineNativeForms
import MumfordUpstream.AlgebraicAffineCartierSections
import Mumford.CubicHypersurfaceTangentBasis
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ClosedImmersionPointTopology
import OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates

/-! The smooth principal divisor is the actual zero locus of the chosen
regular function on native complex points, and its relative tangent rank
is obtained by deleting the normal differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A)

abbrev affinePrincipalDivisorMap := affineOverMap (IsScalarTower.toAlgHom ℂ A (hypersurfaceRing g))

theorem affinePrincipalDivisorPoint_mem_range_iff (q : schemeComplexPoints (affineOver A)) :
    q ∈ Set.range (schemeComplexPoints.map (affinePrincipalDivisorMap A g)) ↔
      RegularFunctions.globalEvaluation q (affineTopEquation A g) = 0 := by
  let B := hypersurfaceRing g
  let h := IsScalarTower.toAlgHom ℂ A B
  let e : AffineComplexPoints.affineComplexPoints A ≃ₜ schemeComplexPoints (affineOver A) :=
    affineSchemePointHomeomorph A
  let e' : AffineComplexPoints.affineComplexPoints B ≃ₜ schemeComplexPoints (affineOver B) :=
    affineSchemePointHomeomorph B
  obtain ⟨χ,rfl⟩ := e.surjective q
  have he (x : AffineComplexPoints.affineComplexPoints B) :
      schemeComplexPoints.map (affinePrincipalDivisorMap A g) (e' x) = e (x.comp h) := by
    exact (affineSchemePointEquiv_comap h x).symm
  have h' : RegularFunctions.globalEvaluation (e χ) (affineTopEquation A g) = χ g := by
    exact (RegularFunctions.globalEvaluation_affine (.of ℂ A) χ _).trans
      (congrArg χ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id g))
  constructor
  · rintro ⟨p,hp⟩
    refine h'.trans ?_
    obtain ⟨x,rfl⟩ := e'.surjective p
    rw [he] at hp
    rw [← e.injective hp]
    change x (Ideal.Quotient.mk (Ideal.span {g}) g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g)),map_zero]
  · intro hp
    have hχ : χ g = 0 := h'.symm.trans hp
    have hker : Ideal.span {g} ≤ RingHom.ker χ.toRingHom := Ideal.span_le.mpr (by
      rintro _ rfl
      exact hχ)
    let x := (QuotientComplexPoints.quotientComplexPointsEquiv (Ideal.span {g})).symm ⟨χ,hker⟩
    refine ⟨e' x,(he x).trans ?_⟩
    have hx : x.comp h = χ := congrArg Subtype.val
      ((QuotientComplexPoints.quotientComplexPointsEquiv (Ideal.span {g})).apply_symm_apply ⟨χ,hker⟩)
    exact congrArg e hx

variable {ι : Type} [Fintype ι]

theorem affine_genericDifferentialRank_eq_card_of_basis [IsDomain A] (b : Basis ι A Ω[A⁄ℂ]) :
    genericDifferentialRank ℂ A = Fintype.card ι := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis b
  change Module.rankAtStalk Ω[A⁄ℂ] (⟨⊥,inferInstance⟩ : PrimeSpectrum A) = _
  rw [show Module.rankAtStalk Ω[A⁄ℂ] (⟨⊥,inferInstance⟩ : PrimeSpectrum A) = Module.finrank A Ω[A⁄ℂ] by simp]
  exact Module.finrank_eq_card_basis b

theorem affinePrincipalDivisor_genericDifferentialRank [IsDomain A] [IsDomain (hypersurfaceRing g)]
    (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (hg : D ℂ A g = b i) :
    genericDifferentialRank ℂ (hypersurfaceRing g) + 1 = genericDifferentialRank ℂ A := by
  classical
  rw [affine_genericDifferentialRank_eq_card_of_basis A b,
    affine_genericDifferentialRank_eq_card_of_basis (hypersurfaceRing g) (hypersurfaceTangentBasis b i g hg)]
  change Fintype.card {j : ι // j ≠ i} + 1 = _
  rw [Fintype.card_subtype_compl (fun j : ι => j = i)]
  have hi : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [Fintype.card_unique]
  exact Nat.sub_add_cancel hi

#print axioms affinePrincipalDivisorPoint_mem_range_iff
#print axioms affinePrincipalDivisor_genericDifferentialRank

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
