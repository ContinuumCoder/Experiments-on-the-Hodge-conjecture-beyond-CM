import MumfordUpstream.WeightOneSplit
import MumfordUpstream.WeightOneEigenlines

/-! Algebraic comparison from the original Mumford period to the abelian
variety realizing its normalized exterior-cube summand. -/

namespace Mumford

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open Mumford.HodgeCircle WeightOne.CM

noncomputable section

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

/-- Once a weight-one Hodge comparison with an actual cube realization is
available, both comparison maps on the original abelian varieties are
rational multiples of algebraic pullbacks and mutually inverse on Betti H¹. -/
theorem algebraic_weight_one_equivalence
    (A B : AbelianVariety) (e : H1 A ≃ₗ[ℚ] H1 B)
    (h₁ : ∀ v, e.toLinearMap.baseChange ℂ v ∈ B.h1Holomorphic ↔ v ∈ A.h1Holomorphic)
    (h₂ : ∀ v, e.toLinearMap.baseChange ℂ v ∈ B.h1Antiholomorphic ↔ v ∈ A.h1Antiholomorphic) :
    ∃ (f : B.toOver ⟶ A.toOver) (g : A.toOver ⟶ B.toOver) (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
      ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = e.toLinearMap) ∧
      ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g = e.symm.toLinearMap) ∧
      (((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g).comp ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) = LinearMap.id) ∧
      (((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f).comp ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) = LinearMap.id) := by
  have hi (v : WeightOne.CM.Complexification (H1 B)) :
      e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ v) = v := by
    have h := congrArg (LinearMap.baseChange ℂ) e.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h v
  have hInv₁ (v) (hv : v ∈ B.h1Holomorphic) : e.symm.toLinearMap.baseChange ℂ v ∈ A.h1Holomorphic := by
    apply (h₁ _).mp
    rwa [hi]
  have hInv₂ (v) (hv : v ∈ B.h1Antiholomorphic) : e.symm.toLinearMap.baseChange ℂ v ∈ A.h1Antiholomorphic := by
    apply (h₂ _).mp
    rwa [hi]
  have algebraic := IntrinsicWeight.Constructions.weight_one_algebraicity
    ComplexGroups.HolomorphicAlgebraicity.ProjectiveGraph.CM.holomorphic_group_hom_is_algebraic
    Albanese.Construction.Mon.exists_albanese geometricAlbaneseComparison
  obtain ⟨m,hm,f,hf,hfBetti⟩ := algebraic A B e.toLinearMap (fun v hv => (h₁ v).mpr hv) (fun v hv => (h₂ v).mpr hv)
  obtain ⟨n,hn,g,hg,hgBetti⟩ := algebraic B A e.symm.toLinearMap hInv₁ hInv₂
  have hfNorm : (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = e.toLinearMap := by
    rw [hfBetti, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hgNorm : (n : ℚ)⁻¹ • AbelianVariety.h1Pullback g = e.symm.toLinearMap := by
    rw [hgBetti, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨f,g,m,n,hm,hn,hf,hg,hfNorm,hgNorm,?_,?_⟩
  · rw [hfNorm, hgNorm]
    apply LinearMap.ext
    exact e.symm_apply_apply
  · rw [hfNorm, hgNorm]
    exact e.comp_symm

#print axioms algebraic_weight_one_equivalence

/-- An equivariant rational comparison at a single circle value with two
distinct characters respects both actual weight-one Hodge types. -/
theorem hodgeTypes_of_weightOne_intertwining
    {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V) (e : U ≃ₗ[ℚ] V)
    (z : ℂˣ) (hz : (z : ℂ) ≠ ↑z⁻¹)
    (hIntertwine : ∀ v, (e.baseChange ℚ ℂ _ _) (weightOneAction H z v) =
      weightOneAction J z ((e.baseChange ℚ ℂ _ _) v)) (ε : Bool) (v : Complexification U) :
    (e.baseChange ℚ ℂ _ _) v ∈ J.signSubspace ε ↔ v ∈ H.signSubspace ε := by
  constructor
  · intro hv
    apply mem_signSubspace_of_weightOne_eigenvector H z hz
    apply (e.baseChange ℚ ℂ _ _).injective
    rw [hIntertwine, map_smul, weightOneAction_of_type J z ε _ hv]
  · intro hv
    apply mem_signSubspace_of_weightOne_eigenvector J z hz
    rw [← hIntertwine, weightOneAction_of_type H z ε _ hv, map_smul]

#print axioms hodgeTypes_of_weightOne_intertwining

end

end Mumford
