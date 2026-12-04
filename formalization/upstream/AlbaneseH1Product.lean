import MumfordUpstream.AbelianH1Product
import OAI.AlgebraicGeometry.Albanese.Construction.Mon
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! The product of the actual Albanese varieties realizes the first
cohomologies of the supporting curves of Section 2. -/

namespace Mumford.AlbaneseH1Product

open CategoryTheory MonoidalCategory
open AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open Mumford.AbelianProducts Mumford.AbelianH1Product
open scoped CategoryTheory.MonObj

noncomputable section

private abbrev base := Over Foundations.Scheme.ProjectiveSpace.complexBase

private theorem baseChange_inverse {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (e : U ≃ₗ[ℚ] V) (x : Complexification U) :
    e.symm.toLinearMap.baseChange ℂ (e.toLinearMap.baseChange ℂ x) = x := by
  have h := congrArg (LinearMap.baseChange ℂ) e.symm_comp
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  exact DFunLike.congr_fun h x

/-- Actual pointed Albanese construction and pullback in the two Hodge types. -/
theorem albanese_h1_realization (C : IntegralProjectiveVariety) (c : 𝟙_ base ⟶ C.toOver) :
    ∃ (A : AbelianVariety) (a : C.toOver ⟶ A.toOver)
      (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] C.rationalCohomology 1)
      (H : WeightOneHodgeStructure (C.rationalCohomology 1)),
      IsAlbaneseMap C c A a ∧ IsCanonicalH1 C H ∧
      e.toLinearMap = (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 1 a).hom ∧
      ∀ x, (x ∈ A.h1Holomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ H.holomorphic) ∧
        (x ∈ A.h1Antiholomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ H.antiholomorphic) := by
  obtain ⟨A, a, ha⟩ := Albanese.Construction.Mon.exists_albanese C.presentation c
  have hAlb : IsAlbaneseMap C c A a := by simpa only [IsAlbaneseMap, MonObj.one_eq_one] using ha
  obtain ⟨HA, HC, e, hA, hC, he, hf, hg⟩ := albanese_h1_hodge_iso C c A a hAlb
  have h10 : HA.holomorphic = A.h1Holomorphic := hA.1
  have h01 : HA.antiholomorphic = A.h1Antiholomorphic := hA.2
  refine ⟨A, a, e, HC, hAlb, hC, he, fun x => ?_⟩
  rw [← h10, ← h01]
  exact ⟨⟨hf x, fun hx => baseChange_inverse e x ▸ hg _ hx⟩,
    ⟨fun hx => hf.map_antiholomorphic hx, fun hx => baseChange_inverse e x ▸ hg.map_antiholomorphic hx⟩⟩

/-- On the actual product of the pointed Albanese varieties, the composed
comparison maps to the direct sum of the canonical `H¹` of the sources. -/
theorem albaneseProduct_h1_realization (n : ℕ) (C : Fin (n + 1) → IntegralProjectiveVariety)
    (c : ∀ i, 𝟙_ base ⟶ (C i).toOver) :
    ∃ (A : Fin (n + 1) → AbelianVariety) (a : ∀ i, (C i).toOver ⟶ (A i).toOver)
      (H : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
      (e : (finiteProduct n A).variety.rationalCohomology 1 ≃ₗ[ℚ] (∀ i, (C i).rationalCohomology 1)),
      (∀ i, IsAlbaneseMap (C i) (c i) (A i) (a i) ∧ IsCanonicalH1 (C i) (H i)) ∧
      (∀ i, (LinearMap.proj i).comp e.toLinearMap =
        ((Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (a i)).hom).comp (componentH1 n A i)) ∧
      ∀ x, (x ∈ (finiteProduct n A).h1Holomorphic ↔ ∀ i,
        ((LinearMap.proj i).comp e.toLinearMap).baseChange ℂ x ∈ (H i).holomorphic) ∧
        (x ∈ (finiteProduct n A).h1Antiholomorphic ↔ ∀ i,
          ((LinearMap.proj i).comp e.toLinearMap).baseChange ℂ x ∈ (H i).antiholomorphic) := by
  choose A a e H ha hH he hTypes using fun i => albanese_h1_realization (C i) (c i)
  let E := (finiteProductH1Equiv n A).trans (LinearEquiv.piCongrRight e)
  have hcomp (i : Fin (n + 1)) : (LinearMap.proj i).comp E.toLinearMap =
      (e i).toLinearMap.comp (componentH1 n A i) := rfl
  refine ⟨A, a, H, E, fun i => ⟨ha i, hH i⟩, fun i => (hcomp i).trans ?_, fun x => ?_⟩
  · rw [he]
  have h := finiteProductH1Equiv_hodge_types n A x
  refine ⟨h.1.trans (forall_congr' fun i => ?_), h.2.trans (forall_congr' fun i => ?_)⟩
  · rw [hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact (hTypes i _).1
  · rw [hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact (hTypes i _).2

#print axioms albaneseProduct_h1_realization

end

end Mumford.AlbaneseH1Product
