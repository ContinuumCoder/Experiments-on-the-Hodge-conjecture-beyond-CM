import MumfordUpstream.ActualExteriorSquare
import MumfordUpstream.GeometricCorrespondences
import OAI.AlgebraicGeometry.ComplexMultiplication.KnownAlgebraicity
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

/-! # Transport along abelian comparisons

A map acting by a scalar on actual degree-one cohomology acts by the
corresponding power on all cohomology. A pair of abelian maps with such a
composite transports algebraicity back along a split factor up to isogeny.
-/

namespace Mumford.AbelianIsogenyTransfer

noncomputable section

open CategoryTheory Opposite OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.ExteriorSquare (HodgeOne CupComparison)
open Mumford.GeometricCorrespondences
open Products.CupCohomology Products.CupCohomologyAlgebra

private def pullback {A B : AbelianVariety} (f : A.toOver ⟶ B.toOver) (n : ℕ) :
    B.variety.rationalCohomology n →ₗ[ℚ] A.variety.rationalCohomology n :=
  (schemeBettiMap (ModuleCat.of ℚ ℚ) n f).hom

private theorem h1Cup_pullback {A B : AbelianVariety} (f : A.toOver ⟶ B.toOver) :
    ∀ (n : ℕ) (v : Fin n → B.variety.rationalCohomology 1),
      pullback f n (B.rationalH1Cup n v) =
        A.rationalH1Cup n (fun i => AbelianVariety.h1Pullback f (v i))
  | 0, _ => by
    simp only [AbelianVariety.rationalH1Cup, singularCohomologyCupUnit, cohomologyCupUnit]
    change Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (schemeComplexPointsFunctor.map f) 0 _ = _
    rw [Cohomology.Singular.RepresentativesNaturality.singularCohomologyPullback_class]
    congr 1
    apply Subtype.ext
    exact Products.Cup.cupUnit_pullback (TopCat.toSSet.map (schemeComplexPointsFunctor.map f))
  | n + 1, v => by
    unfold AbelianVariety.rationalH1Cup
    change Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (schemeComplexPointsFunctor.map f) (n + 1) (singularCohomologyCup _ n 1 _ _) = _
    rw [Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
    change singularCohomologyCup _ n 1 (pullback f n (B.rationalH1Cup n (Fin.init v))) _ = _
    rw [h1Cup_pullback f n (Fin.init v)]
    rfl

/-- Cup normalization makes the exterior comparison natural for actual abelian maps. -/
theorem pullback_exterior {A B : AbelianVariety} {H : HodgeOne A} {K : HodgeOne B}
    (CA : CupComparison A H) (CB : CupComparison B K) (f : A.toOver ⟶ B.toOver) (n : ℕ) :
    (pullback f n).comp (CB.rational n).toLinearMap =
      (CA.rational n).toLinearMap.comp (exteriorPower.map n (AbelianVariety.h1Pullback f)) := by
  apply exteriorPower.linearMap_ext
  ext v
  change pullback f n (CB.rational n (exteriorPower.ιMulti ℚ n v)) =
    CA.rational n (exteriorPower.map n (AbelianVariety.h1Pullback f) (exteriorPower.ιMulti ℚ n v))
  rw [CB.wedge, exteriorPower.map_apply_ιMulti, CA.wedge]
  exact h1Cup_pullback f n v

private theorem pullback_scalar {A : AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (f : A.toOver ⟶ A.toOver) (s : ℚ) (hs : AbelianVariety.h1Pullback f = s • LinearMap.id)
    (n : ℕ) : pullback f n = s ^ n • LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨x, rfl⟩ := (C.rational n).surjective a
  have he : exteriorPower.map n (AbelianVariety.h1Pullback f) = s ^ n • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map n (AbelianVariety.h1Pullback f) (exteriorPower.ιMulti ℚ n v) =
      s ^ n • exteriorPower.ιMulti ℚ n v
    rw [exteriorPower.map_apply_ιMulti, hs]
    change exteriorPower.ιMulti ℚ n (fun i => s • v i) = s ^ n • exteriorPower.ιMulti ℚ n v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (exteriorPower.ιMulti ℚ n).map_smul_univ (fun _ => s) v
  have h := DFunLike.congr_fun (pullback_exterior C C f n) x
  simpa only [he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] using h

/-- If two abelian maps compose to a nonzero scalar on `H¹`, the Hodge
conjecture descends along the resulting retraction in every codimension. -/
theorem hodge_of_split_factor {A B : AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (f : B.toOver ⟶ A.toOver) (g : A.toOver ⟶ B.toOver) {s : ℚ} (hs : s ≠ 0)
    (hgf : AbelianVariety.h1Pullback (g ≫ f) = s • LinearMap.id) (p : ℕ)
    (hB : ∀ a, B.variety.IsRationalHodgeClass p a → a ∈ B.variety.geometricAlgebraicClasses p)
    (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    a ∈ A.variety.geometricAlgebraicClasses p := by
  have hb : B.variety.IsRationalHodgeClass p (evenPullback f p a) :=
    Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.isRationalHodgeClass_pullback f p ha
  have hz := evenPullback_preserves_algebraic g p _ (hB _ hb)
  have hcomp : evenPullback g p (evenPullback f p a) = pullback (g ≫ f) (p + p) a := by
    let F := schemeBettiFunctor (ModuleCat.of ℚ ℚ) (p + p)
    change (F.map f.op ≫ F.map g.op) a = (F.map (f.op ≫ g.op)) a
    rw [F.map_comp]
  rw [hcomp, pullback_scalar C _ s hgf, LinearMap.smul_apply, LinearMap.id_apply] at hz
  have h := (A.variety.geometricAlgebraicClasses p).smul_mem (s ^ (p + p))⁻¹ hz
  simpa only [inv_smul_smul₀ (pow_ne_zero _ hs)] using h

#print axioms pullback_exterior
#print axioms hodge_of_split_factor

end

end Mumford.AbelianIsogenyTransfer
