import MumfordUpstream.PolynomialFlatFibreStalk
import MumfordUpstream.ClosedStalkComponentLength
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.CartierCycle
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.EmbeddedDivisorDimension
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.GlobalWeightDivisorOrder

/-! The actual fibre multiplicities are the weighted sum of the
principal orders on the irreducible components of the total family. -/

namespace MumfordUpstream.PolynomialFlatFibreCycleCoefficients

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open MumfordUpstream.PolynomialFibrePrincipalOpen MumfordUpstream.PolynomialFlatFibreStalk
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Thom.IntersectionGeometry
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Stalk.DivisorSupport
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Line := Spec (.of ℂ[X])

theorem cartier_coefficient {Z : Scheme} [IsNoetherian Z] (f : Z ⟶ Line)
    (c : ℂ) (W : IrreducibleCloseds Z) (z : Z) :
    Principal.CartierCycle.BundleCycles.principalCartierPointCycle (f.appTop (equation c)) W z =
      GlobalParameterSum.Weights.weight Z z (Affine.ParameterFiber.germ ℂ f z c) W := by
  classical
  by_cases hz : z ∈ (W : Set Z)
  · let w := supportPreimage W z hz
    have hw : reducedSupportι W w = z := supportPreimage_spec W z hz
    have hc := Graded.GlobalSpecialization.BundleCycles.schemePrincipalPointDivisor_at_support W
      (Principal.CartierCycle.BundleCycles.supportRegularFunction (f.appTop (equation c)) W) w
    rw [hw] at hc
    change Principal.CartierCycle.BundleCycles.principalCartierPointCycle (f.appTop (equation c)) W z = _ at hc
    rw [hc, GlobalWeightDivisorOrder.order Z z _ W hz]
    congr 2
    rw [Affine.ParameterRestriction.support, germ_eq_global]
    unfold Principal.CartierCycle.BundleCycles.supportRegularFunction RegularDivisor.BundleCycles.globalFunctionFieldElement
    rw [Scheme.Hom.comp_appTop]
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (reducedSupportScheme W)
      (x := w) (by trivial) ((reducedSupportι W).appTop (f.appTop (equation c)))).symm
  · have hn : z ∉ Set.range (reducedSupportι W) := by rwa [range_reducedSupportι]
    rw [GlobalParameterSum.Weights.weight, dite_eq_right hz]
    unfold Principal.CartierCycle.BundleCycles.principalCartierPointCycle
      Graded.GlobalSpecialization.BundleCycles.schemePrincipalPointDivisor
    exact Finsupp.embDomain_of_notMem_range _ _ _ hn

theorem cartier_coefficient_dimension {Z : Scheme} [IsNoetherian Z] (f : Z ⟶ Line)
    (g : Z ⟶ OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (c : ℂ) (W : IrreducibleCloseds Z) (z : Z)
    (hn : Principal.CartierCycle.BundleCycles.principalCartierPointCycle (f.appTop (equation c)) W z ≠ 0) :
    OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm z) g + 1 =
    OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimension.supportTranscendenceDimension W g := by
  have hz : z ∈ Set.range (reducedSupportι W) := by
    by_contra h
    apply hn
    unfold Principal.CartierCycle.BundleCycles.principalCartierPointCycle
      Graded.GlobalSpecialization.BundleCycles.schemePrincipalPointDivisor
    exact Finsupp.embDomain_of_notMem_range _ _ _ h
  obtain ⟨w, rfl⟩ := hz
  apply EmbeddedDivisorDimension.order Z g W
    (Principal.CartierCycle.BundleCycles.supportRegularFunction (f.appTop (equation c)) W) w
  intro hv
  apply hn
  unfold Principal.CartierCycle.BundleCycles.principalCartierPointCycle
  rw [Graded.GlobalSpecialization.BundleCycles.schemePrincipalPointDivisor_at_support, hv, Int.cast_zero]

variable {Z Y : Scheme} (j : Y ⟶ Z) [IsClosedImmersion j]

/-- Closure of the actual generic point in the ambient scheme. -/
def totalSupport (D : irreducibleComponents Y) : IrreducibleCloseds Z :=
  irreducibleSetEquivPoints.symm (j (componentGenericPoint Y D))

theorem totalSupport_injective : Function.Injective (totalSupport j) := by
  intro D E he
  have hη := j.isClosedEmbedding.injective (irreducibleSetEquivPoints.symm.injective he)
  apply Subtype.ext
  exact (D.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ D.property)).symm.trans
    ((congrArg (fun x : Y => closure {x}) hη).trans
      (E.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ E.property)))

abbrev multiplicity {V : Scheme} (D : irreducibleComponents V) : ℚ :=
  (Module.length (V.presheaf.stalk (componentGenericPoint V D))
    (V.presheaf.stalk (componentGenericPoint V D))).toNat

variable [IsIntegral Z] [IsLocallyNoetherian Z] [IsNoetherian Y]
variable {T : Scheme} {f : Z ⟶ Line} [Flat f] [Flat (j ≫ f)] {i : T ⟶ Z}
  {b : T ⟶ Spec (.of ℂ)} {c : ℂ} (h : IsPullback i b f (evalPoint c))

include h in
theorem fibre_multiplicity (C : irreducibleComponents (pullback i j : Scheme)) :
    letI := (NoetherianSpace.finite_irreducibleComponents (α := Y)).fintype
    let z := j (pullback.snd i j (componentGenericPoint (pullback i j) C))
    multiplicity C =
      ∑ D : irreducibleComponents Y, multiplicity D *
        GlobalParameterSum.Weights.weight Z z (Affine.ParameterFiber.germ ℂ f z c) (totalSupport j D) := by
  classical
  let := (NoetherianSpace.finite_irreducibleComponents (α := Y)).fintype
  let x := componentGenericPoint (pullback i j) C
  let y := pullback.snd i j x
  let z := j y
  let R := Z.presheaf.stalk z
  let A := Y.presheaf.stalk y
  let : Algebra R A := (j.stalkMap y).hom.toAlgebra
  let r := Affine.ParameterFiber.germ ℂ f z c
  let V := Finset.univ.image (totalSupport j)
  let m (W : IrreducibleCloseds Z) : ℚ :=
    ∑ D : irreducibleComponents Y, if totalSupport j D = W then multiplicity D else 0
  have hmv (D : irreducibleComponents Y) : m (totalSupport j D) = multiplicity D := by
    dsimp [m]
    rw [Finset.sum_eq_single D]
    · simp
    · intro E _ he
      exact ite_eq_right fun heq => he (totalSupport_injective j heq)
    · exact fun h => (h (Finset.mem_univ D)).elim
  have hr : r ∈ maximalIdeal R := germ_in_maximalIdeal j h x
  obtain ⟨S, hS, hlen⟩ := exists_weighted_order_at_fibre_component j h C
  have hSD (p : PrimeSpectrum R) (hp : p ∈ S) :
      ∃ D, totalSupport j D = Stalk.DivisorSupport.primeClosure Z z p := by
    obtain ⟨D, hD⟩ := exists_total_component_at_nonclosed_prime j h C p ((hS p).mp hp).1 ((hS p).mp hp).2
    exact ⟨D, congrArg irreducibleSetEquivPoints.symm hD⟩
  have hmr (p : PrimeSpectrum R) (hp : p ∈ S) :
      ((FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal)
        (ModuleCat.of R A)).toNat : ℚ) = m (Stalk.DivisorSupport.primeClosure Z z p) := by
    obtain ⟨D, hD⟩ := hSD p hp
    have hp' : RingHom.ker (j.stalkMap y).hom ≤ p.asIdeal := by
      have h := (mem_support_iff j y p).mpr ((hS p).mp hp).1
      rwa [Module.support_of_algebra] at h
    have he := ClosedStalkComponentLength.length j y p hp'
    let q := Closed.StalkPrime.prime j y p hp'
    have hη : Y.fromSpecStalk y q = componentGenericPoint Y D := by
      apply j.isClosedEmbedding.injective
      exact (Closed.StalkPrime.image j y p hp').trans (irreducibleSetEquivPoints.symm.injective hD).symm
    change FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal) (ModuleCat.of R A) =
      Module.length (Y.presheaf.stalk (Y.fromSpecStalk y q)) (Y.presheaf.stalk (Y.fromSpecStalk y q)) at he
    rw [hη] at he
    rw [← hD, hmv]
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℚ)) he
  have hin (p : PrimeSpectrum R) (hp : p ∈ S) :
      Stalk.DivisorSupport.primeClosure Z z p ∈ V ∧ r ∉ p.asIdeal := by
    obtain ⟨D, hD⟩ := hSD p hp
    refine ⟨Finset.mem_image.mpr ⟨D, Finset.mem_univ D, hD⟩, ?_⟩
    exact Parameter.WeightedEuler.avoid R (ModuleCat.of R A) r
      (isolated_at_fibre_component j h C) p ((mem_support_iff j y p).mpr ((hS p).mp hp).1)
      ((hS p).mp hp).2
  have hout (p : PrimeSpectrum R) (hpne : p ≠ closedPoint R) (hpS : p ∉ S) :
      m (Stalk.DivisorSupport.primeClosure Z z p) = 0 := by
    apply Finset.sum_eq_zero
    intro D _
    refine ite_eq_right fun hD => hpS ((hS p).mpr ⟨?_, hpne⟩)
    exact ⟨componentGenericPoint Y D, irreducibleSetEquivPoints.symm.injective hD⟩
  change multiplicity C = _
  change multiplicity C = _ at hlen
  rw [hlen]
  calc
    _ = ∑ p ∈ S, m (Stalk.DivisorSupport.primeClosure Z z p) *
        ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal r)).toNat : ℚ) := by
      exact Finset.sum_congr rfl fun p hp => congrArg (· * _) (hmr p hp)
    _ = ∑ W ∈ V, m W * GlobalParameterSum.Weights.weight Z z r W :=
      GlobalParameterSum.reindex Z z r hr m V S hin hout
    _ = _ := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun D _ => congrArg (· * _) (hmv D)
      · exact fun A _ B _ hAB => totalSupport_injective j hAB

#print axioms fibre_multiplicity
#print axioms cartier_coefficient
#print axioms cartier_coefficient_dimension

end
end MumfordUpstream.PolynomialFlatFibreCycleCoefficients
