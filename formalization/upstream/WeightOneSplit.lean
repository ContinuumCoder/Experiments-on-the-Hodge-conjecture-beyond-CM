import MumfordUpstream.RiemannRealization
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.IntrinsicWeight
import OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.ProjectiveGraph
import OAI.AlgebraicGeometry.Albanese.Construction.Mon
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! # The abelian factor in the support argument

The two maps of a polarized weight-one summand are realized by rational
multiples of pullbacks of actual algebraic group morphisms. Their composite
is checked on rational Betti cohomology.
-/

namespace Mumford

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo

/-- The native Albanese construction identifies the two weight-one Hodge structures. -/
theorem geometricAlbaneseComparison : Transport.Constructions.HodgeComparisonInput := by
  intro X x₀ A a ha
  obtain ⟨HA, HX, e, hA, hX, he, hh, hi⟩ :=
    Albanese.HodgeComparisonIs.CM.Construction.albanese_h1_hodge_iso X x₀ A a ha
  exact ⟨HA, HX, e, hA, hX, he, hh, hi⟩

/-- Starting from the split Hodge maps into and out of the curve Albanese
cohomology, realize the summand and both maps on actual abelian varieties. -/
theorem splitWeightOneRealization
    (A : AbelianVariety) {V : Type} [AddCommGroup V] [Module ℚ V]
    (H : WeightOne.CM.WeightOneHodgeStructure V)
    (P : CM.Polarization.WeightOnePolarization H)
    (inclusion : V →ₗ[ℚ] A.variety.rationalCohomology 1)
    (retraction : A.variety.rationalCohomology 1 →ₗ[ℚ] V)
    (hsplit : retraction.comp inclusion = LinearMap.id)
    (hi10 : ∀ x ∈ H.holomorphic, inclusion.baseChange ℂ x ∈ A.h1Holomorphic)
    (hi01 : ∀ x ∈ H.antiholomorphic, inclusion.baseChange ℂ x ∈ A.h1Antiholomorphic)
    (hr10 : ∀ x ∈ A.h1Holomorphic, retraction.baseChange ℂ x ∈ H.holomorphic)
    (hr01 : ∀ x ∈ A.h1Antiholomorphic, retraction.baseChange ℂ x ∈ H.antiholomorphic) :
    ∃ (B : CMKnownResults.CM.HodgeRealization H)
      (f : A.toOver ⟶ B.abelianVariety.toOver) (g : B.abelianVariety.toOver ⟶ A.toOver)
      (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
      (((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f).comp B.comparison.toLinearMap = inclusion) ∧
      (B.comparison.symm.toLinearMap.comp ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) = retraction) ∧
      (((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g).comp
        ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) = LinearMap.id) := by
  obtain ⟨B⟩ := polarizedWeightOneH1Realized H P
  let e := B.comparison
  let i := inclusion.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp retraction
  have hc (x : WeightOne.CM.Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
      e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) = x := by
    have h := congrArg (LinearMap.baseChange ℂ) e.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h x
  have hi (x) (hx : x ∈ B.abelianVariety.h1Holomorphic) : i.baseChange ℂ x ∈ A.h1Holomorphic := by
    simp only [i, LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hi10
    apply (B.holomorphic _).mp
    change e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) ∈ _
    simpa only [hc x] using hx
  have hi' (x) (hx : x ∈ B.abelianVariety.h1Antiholomorphic) :
      i.baseChange ℂ x ∈ A.h1Antiholomorphic := by
    simp only [i, LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hi01
    apply (B.antiholomorphic _).mp
    change e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) ∈ _
    simpa only [hc x] using hx
  have hr (x) (hx : x ∈ A.h1Holomorphic) : r.baseChange ℂ x ∈ B.abelianVariety.h1Holomorphic := by
    simp only [r, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact (B.holomorphic _).mpr (hr10 x hx)
  have hr' (x) (hx : x ∈ A.h1Antiholomorphic) : r.baseChange ℂ x ∈ B.abelianVariety.h1Antiholomorphic := by
    simp only [r, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact (B.antiholomorphic _).mpr (hr01 x hx)
  have algebraic := IntrinsicWeight.Constructions.weight_one_algebraicity
    ComplexGroups.HolomorphicAlgebraicity.ProjectiveGraph.CM.holomorphic_group_hom_is_algebraic
    Albanese.Construction.Mon.exists_albanese geometricAlbaneseComparison
  obtain ⟨m, hm, f, hf, hif⟩ := algebraic B.abelianVariety A i hi hi'
  obtain ⟨n, hn, g, hg, hrg⟩ := algebraic A B.abelianVariety r hr hr'
  have hfn : (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = i := by
    rw [hif, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hgn : (n : ℚ)⁻¹ • AbelianVariety.h1Pullback g = r := by
    rw [hrg, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨B, f, g, m, n, hm, hn, hf, hg, ?_, ?_, ?_⟩
  · rw [hfn]
    ext x
    change inclusion (e.symm (e x)) = inclusion x
    rw [e.symm_apply_apply]
  · rw [hgn]
    ext x
    change e.symm (e (retraction x)) = retraction x
    exact e.symm_apply_apply _
  · rw [hfn, hgn]
    ext x
    have h := DFunLike.congr_fun hsplit (e.symm x)
    change retraction (inclusion (e.symm x)) = e.symm x at h
    change e (retraction (inclusion (e.symm x))) = x
    rw [h, e.apply_symm_apply]

#print axioms splitWeightOneRealization

end Mumford
