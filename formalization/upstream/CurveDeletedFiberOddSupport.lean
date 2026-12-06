import MumfordUpstream.CurveDeletedFiberSupport
import Mathlib.LinearAlgebra.DFinsupp

/-! # Odd compact classes supported on the omitted fibres -/

namespace MumfordUpstream.CurveDeletedFiberOddSupport

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open MumfordUpstream.CurveDeletedFiberSupport
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Q := ModuleCat.of ℚ ℚ

private theorem preserves_fibreComplement {X B : TopCat.{0}} (p : X ⟶ B) (σ : X ⟶ X)
    (hσ : σ ≫ p = p) (b : B) : MapsTo σ (p ⁻¹' {b})ᶜ (p ⁻¹' {b})ᶜ := by
  intro x hx
  change p (σ x) ≠ b
  have he : p (σ x) = p x := ConcreteCategory.congr_hom hσ x
  rw [he]
  exact hx

/-- The rational pullback of the involution on the actual closed fibre support. -/
def omittedFibrePullback {X B : TopCat.{0}} (p : X ⟶ B) (σ : X ⟶ X)
    (hσ : σ ≫ p = p) (b : B) (n : ℕ) :
    rationalSupportCohomology X (p ⁻¹' {b}) n ⟶ rationalSupportCohomology X (p ⁻¹' {b}) n :=
  relativeSingularCohomologyMap Q σ (preserves_fibreComplement p σ hσ b) n

private theorem omittedFibrePullback_forget {X B : TopCat.{0}} (p : X ⟶ B) (σ : X ⟶ X)
    (hσ : σ ≫ p = p) (b : B) (n : ℕ) :
    omittedFibrePullback p σ hσ b n ≫ forgetSupported X (p ⁻¹' {b}) n =
      forgetSupported X (p ⁻¹' {b}) n ≫ Functor.singularCohomologyPullback Q σ n := by
  have he := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (relativeCochainInclusion_naturality Q σ (preserves_fibreComplement p σ hσ b))
  simp only [HomologicalComplex.homologyMap_comp] at he
  exact he

private theorem omittedFibrePullback_involutive {X B : TopCat.{0}} (p : X ⟶ B) (σ : X ⟶ X)
    (hσ : σ ≫ p = p) (hσ₂ : σ ≫ σ = 𝟙 X) (b : B) (n : ℕ) :
    omittedFibrePullback p σ hσ b n ≫ omittedFibrePullback p σ hσ b n = 𝟙 _ := by
  let A := (p ⁻¹' ({b} : Set B))ᶜ
  let j := relativeCochainInclusion Q X A
  let F := relativeSingularCochainsMap Q σ (preserves_fibreComplement p σ hσ b)
  have hF : F ≫ j = j ≫ Functor.singularPullback Q σ :=
    relativeCochainInclusion_naturality Q σ _
  have hF₂ : F ≫ F = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hF, ← Category.assoc F j, hF, Category.assoc,
      ← Functor.singularPullback_comp, hσ₂, Functor.singularPullback_id, Category.comp_id, Category.id_comp]
  change HomologicalComplex.homologyMap F n ≫ HomologicalComplex.homologyMap F n = _
  rw [← HomologicalComplex.homologyMap_comp, hF₂, HomologicalComplex.homologyMap_id]

/-- An odd compact residual has a finite sum of actual odd relative lifts,
one on each omitted fibre, for the original involution over the base. -/
theorem exists_odd_deletedFibre_lifts {X B : TopCat.{0}} [T1Space B]
    (p : X ⟶ B) (σ : X ⟶ X) (hσ : σ ≫ p = p) (hσ₂ : σ ≫ σ = 𝟙 X)
    (D : Finset B) (n : ℕ) (x : Basic.singularCohomology Q X n)
    (hres : subspaceCohomologyRestriction Q X (p ⁻¹' (D : Set B)ᶜ) n x = 0)
    (hodd : Functor.singularCohomologyPullback Q σ n x = -x) :
    ∃ u : ∀ b : B, rationalSupportCohomology X (p ⁻¹' {b}) n,
      (∀ b, omittedFibrePullback p σ hσ b n (u b) = -u b) ∧
      (∑ b ∈ D, forgetSupported X (p ⁻¹' {b}) n (u b)) = x := by
  classical
  have hk : x ∈ ⨆ b ∈ D, (forgetSupported X (p ⁻¹' {b}) n).hom.range := by
    rw [← deletedFibres_restriction_kernel]
    exact hres
  obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hk
  choose w hw using fun b => (v b).property
  let a (b : B) := omittedFibrePullback p σ hσ b n
  let f (b : B) := forgetSupported X (p ⁻¹' {b}) n
  let t := Functor.singularCohomologyPullback Q σ n
  let u (b : B) := (1 / 2 : ℚ) • (w b - a b (w b))
  refine ⟨u, ?_, ?_⟩
  · intro b
    have h := ConcreteCategory.congr_hom (omittedFibrePullback_involutive p σ hσ hσ₂ b n) (w b)
    change a b (a b (w b)) = w b at h
    change a b ((1 / 2 : ℚ) • (w b - a b (w b))) = -((1 / 2 : ℚ) • (w b - a b (w b)))
    change (a b).hom ((1 / 2 : ℚ) • (w b - (a b).hom (w b))) = _
    rw [map_smul, map_sub]
    change (1 / 2 : ℚ) • (a b (w b) - a b (a b (w b))) = _
    rw [h, ← smul_neg, neg_sub]
  · have he (b : B) : f b (a b (w b)) = t (f b (w b)) :=
      ConcreteCategory.congr_hom (omittedFibrePullback_forget p σ hσ b n) (w b)
    have hs : ∑ b ∈ D, f b (w b) = x := by
      calc
        _ = ∑ b ∈ D, (v b : Basic.singularCohomology Q X n) :=
          Finset.sum_congr rfl (fun b _ => hw b)
        _ = x := hv
    have hom (b : B) : f b (u b) = (1 / 2 : ℚ) • (f b (w b) - t (f b (w b))) := by
      change (f b).hom ((1 / 2 : ℚ) • (w b - a b (w b))) = _
      rw [map_smul, map_sub]
      change (1 / 2 : ℚ) • (f b (w b) - f b (a b (w b))) = _
      rw [he]
    change (∑ b ∈ D, f b (u b)) = x
    simp only [hom, ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [show ∑ b ∈ D, t (f b (w b)) = t (∑ b ∈ D, f b (w b)) from
      (map_sum t.hom (fun b => f b (w b)) D).symm, hs]
    change (1 / 2 : ℚ) • (x - Functor.singularCohomologyPullback Q σ n x) = x
    rw [hodd, sub_neg_eq_add, ← two_smul ℚ x, smul_smul]
    norm_num

#print axioms exists_odd_deletedFibre_lifts

end

end MumfordUpstream.CurveDeletedFiberOddSupport
