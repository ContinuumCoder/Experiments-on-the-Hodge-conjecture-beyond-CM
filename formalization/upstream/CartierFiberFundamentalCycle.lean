import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle
import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.CartierDivisor
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.CartierFiber
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Fundamental cycles of principal scheme fibers

At the generic point of any component of a principal scheme fiber, its
actual local ring is the quotient stalk by the equation. This identifies
the multiplicity in the fiber's fundamental cycle with the coefficient
of the Cartier divisor on the integral total space.
-/

namespace Mumford.CartierFiberFundamentalCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev componentPoint (X : Scheme.{0}) (C : irreducibleComponents X) :=
  FiberFundamentalCycle.BundleCycles.componentGenericPoint X C

private theorem componentPoint_closure {X : Scheme.{0}} (C : irreducibleComponents X) :
    closure {componentPoint X C} = C.val :=
  C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)

private theorem componentPoint_injective (X : Scheme.{0}) : Function.Injective (componentPoint X) := by
  intro C D h
  apply Subtype.ext
  rw [← componentPoint_closure C, ← componentPoint_closure D, h]

private theorem length_self_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let : Algebra R S := e.toRingHom.toAlgebra
  let eA : R ≃ₐ[R] S := { e with commutes' := fun _ => rfl }
  exact eA.toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective (R := S) (M := S) e.surjective)

variable {X S : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (y : S) [IsClosedImmersion (f.fiberι y)]
variable (a : Γ(X, ⊤)) (ha : a ≠ 0)

local notation "Z" => f.fiber y
local notation "i" => f.fiberι y
local notation "germAt" => fun x : X => X.presheaf.germ ⊤ x (by trivial) a

include ha

omit [LocallyOfFiniteType f] [QuasiCompact f] in
private theorem component_multiplicity (C : irreducibleComponents Z)
    (hker : RingHom.ker ((i).stalkMap (componentPoint Z C)).hom = Ideal.span {germAt (i (componentPoint Z C))}) :
    coheight (i (componentPoint Z C)) = 1 ∧
      RegularDivisor.BundleCycles.regularFunctionDivisor X a (i (componentPoint Z C)) =
        ((Module.length ((Z).presheaf.stalk (componentPoint Z C))
          ((Z).presheaf.stalk (componentPoint Z C))).toNat : ℤ) := by
  let z := componentPoint Z C
  let x := i z
  let R := X.presheaf.stalk x
  let T := (Z).presheaf.stalk z
  let t : R := germAt x
  let I : Ideal R := Ideal.span {t}
  let g : R →+* T := ((i).stalkMap z).hom
  have hs : Function.Surjective g := (i).stalkMap_surjective z
  have hI : RingHom.ker g = I := hker
  let e : (R ⧸ I) ≃+* T := hI ▸ g.quotientKerEquivOfSurjective hs
  have ht : t ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral X x (by trivial))).mpr ha
  have htmax : t ∈ IsLocalRing.maximalIdeal R := by
    apply IsLocalRing.le_maximalIdeal (J := I)
    · rw [← hI]
      exact RingHom.ker_ne_top g
    · exact Ideal.subset_span (Set.mem_singleton t)
  have hz : coheight z = 0 := FiberFundamentalCycle.BundleCycles.componentGenericPoint_coheight Z C
  have hlo : 1 ≤ (IsLocalRing.maximalIdeal R).height :=
    (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr ht)).trans
      (Ideal.height_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htmax)))
  have hhi := Ideal.height_le_ringKrullDim_quotient_add_one htmax
  change ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 at hhi
  rw [ringKrullDim_eq_of_ringEquiv e] at hhi
  change ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) ≤ ringKrullDim ((Z).presheaf.stalk z) + 1 at hhi
  rw [ringKrullDim_stalk_eq_coheight, hz, WithBot.coe_zero, zero_add] at hhi
  have hm : (IsLocalRing.maximalIdeal R).height = 1 := le_antisymm (by exact_mod_cast hhi) hlo
  have hx : coheight x = 1 := by
    rw [← WithBot.coe_inj, ← ringKrullDim_stalk_eq_coheight]
    change ringKrullDim R = ((1 : ℕ∞) : WithBot ℕ∞)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hm]
  refine ⟨hx, ?_⟩
  change RegularDivisor.BundleCycles.regularFunctionDivisor X a x = ((Module.length T T).toNat : ℤ)
  rw [RegularDivisor.BundleCycles.regularFunctionDivisor_coeff_length X a ha x hx]
  have hlen : Module.length R (R ⧸ I) = Module.length T T :=
    (Module.length_eq_of_surjective (R := R ⧸ I) (M := R ⧸ I)
      Ideal.Quotient.mk_surjective).trans (length_self_ringEquiv e)
  exact congrArg (fun r : ℕ∞ => (r.toNat : ℤ)) hlen

/-- On an actual scheme fiber with principal ideal, the Cartier divisor
equals the full fiber fundamental cycle in the integral total space,
including the multiplicities of nonreduced fiber components. -/
theorem fiberFundamentalPointCycle_eq_cartier
    (hrange : Set.range i = (X.basicOpen a : Set X)ᶜ)
    (hker : ∀ z : Z, RingHom.ker ((i).stalkMap z).hom = Ideal.span {germAt (i z)}) :
    FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle f y =
      Finsupp.mapRange (fun n : ℤ => (n : ℚ)) Int.cast_zero
        (RegularDivisor.BundleCycles.regularFunctionDivisor X a) := by
  classical
  let := (NoetherianSpace.finite_irreducibleComponents (α := Z)).fintype
  let j : irreducibleComponents Z → X := fun C => i (componentPoint Z C)
  have hj : Function.Injective j := (i).isClosedEmbedding.injective.comp (componentPoint_injective Z)
  have hmult (C : irreducibleComponents Z) := component_multiplicity f y a ha C (hker (componentPoint Z C))
  ext x
  change ((∑ C : irreducibleComponents Z, Finsupp.single (j C)
      ((Module.length ((Z).presheaf.stalk (componentPoint Z C))
        ((Z).presheaf.stalk (componentPoint Z C))).toNat : ℚ)) : X →₀ ℚ) x =
    (RegularDivisor.BundleCycles.regularFunctionDivisor X a x : ℚ)
  rw [Finsupp.finsetSum_apply]
  by_cases h : x ∈ Set.range j
  · obtain ⟨C, rfl⟩ := h
    rw [Finset.sum_eq_single C]
    · rw [Finsupp.single_eq_same, (hmult C).2]
      norm_cast
    · intro D _ hDC
      exact Finsupp.single_eq_of_ne (fun he => hDC (hj he.symm))
    · simp
  · have hzero : RegularDivisor.BundleCycles.regularFunctionDivisor X a x = 0 := by
      by_contra hn
      have hc : coheight x = 1 := by
        by_contra hc
        exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hc _)
      have hx : x ∈ Set.range i := by
        rw [hrange]
        exact RegularDivisor.BundleCycles.regularFunctionDivisor_support_subset X a (Finsupp.mem_support_iff.mpr hn)
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨C, hC, hz⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z} isIrreducible_singleton
      let D : irreducibleComponents Z := ⟨C, hC⟩
      have hspec : componentPoint Z D ⤳ z := by
        rw [specializes_iff_mem_closure, componentPoint_closure]
        exact hz (Set.mem_singleton z)
      have he := Integral.CartierDivisor.BundleCycles.specializes_eq_of_coheight_one
        (hspec.map (i).continuous) (hmult D).1 hc
      exact h ⟨D, he⟩
    rw [hzero, Int.cast_zero]
    exact Finset.sum_eq_zero fun C _ => Finsupp.single_eq_of_ne (fun he => h ⟨C, he.symm⟩)

#print axioms fiberFundamentalPointCycle_eq_cartier

/-- An affine principal presentation of the actual fiber gives precisely
the Cartier multiplicities. The local equation transports through the
native closed-immersion stalk map. -/
theorem fiberFundamentalPointCycle_eq_cartier_of_affine
    (hrange : Set.range i = (X.basicOpen a : Set X)ᶜ)
    (hlocal : ∀ z : Z, ∃ (U : X.Opens), IsAffineOpen U ∧ i z ∈ U ∧
      RingHom.ker ((i).app U).hom = Ideal.span {X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op a}) :
    FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle f y =
      Finsupp.mapRange (fun n : ℤ => (n : ℚ)) Int.cast_zero
        (RegularDivisor.BundleCycles.regularFunctionDivisor X a) := by
  apply fiberFundamentalPointCycle_eq_cartier f y a ha hrange
  intro z
  obtain ⟨U, hU, hz, hk⟩ := hlocal z
  rw [Closed.ImmersionStalkKernel.BundleCycles.closedImmersion_principal_stalk_kernel i U hU z hz _ hk,
    X.presheaf.germ_res_apply]

#print axioms fiberFundamentalPointCycle_eq_cartier_of_affine

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X] ha

private abbrev supportScheme {Y : Scheme.{0}} (W : IrreducibleCloseds Y) :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint.reducedSupportScheme W

private abbrev supportInclusion {Y : Scheme.{0}} (W : IrreducibleCloseds Y) :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint.reducedSupportι W

/-- Pushed into the ambient scheme, the actual fundamental cycle of the
principal fiber on an integral support is the Cartier intersection cycle
used by the principal-fiber Betti comparison. -/
theorem supportedFiberFundamentalPointCycle_eq_cartier
    {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] (W : IrreducibleCloseds Y)
    (p : supportScheme W ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : S) [IsClosedImmersion (p.fiberι s)] (b : Γ(Y, ⊤))
    (hb : (supportInclusion W).appTop b ≠ 0)
    (hrange : Set.range (p.fiberι s) = ((supportScheme W).basicOpen ((supportInclusion W).appTop b) :
      Set (supportScheme W))ᶜ)
    (hlocal : ∀ z : p.fiber s, ∃ (U : (supportScheme W).Opens), IsAffineOpen U ∧ p.fiberι s z ∈ U ∧
      RingHom.ker ((p.fiberι s).app U).hom =
        Ideal.span {(supportScheme W).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
          ((supportInclusion W).appTop b)}) :
    Finsupp.mapDomain (supportInclusion W)
      (FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle p s) =
      Principal.CartierCycle.BundleCycles.principalCartierPointCycle b W := by
  rw [fiberFundamentalPointCycle_eq_cartier_of_affine p s _ hb hrange hlocal]
  let e : supportScheme W ↪ Y := ⟨supportInclusion W, (supportInclusion W).isClosedEmbedding.injective⟩
  let c : supportScheme W →₀ ℚ := Finsupp.mapRange (fun n : ℤ => (n : ℚ)) Int.cast_zero
    (RegularDivisor.BundleCycles.regularFunctionDivisor (supportScheme W) ((supportInclusion W).appTop b))
  change Finsupp.mapDomain e c = Finsupp.embDomain e c
  exact (Finsupp.embDomain_eq_mapDomain e c).symm

#print axioms supportedFiberFundamentalPointCycle_eq_cartier

/-- The comparison with the genuine fiber fundamental cycle retains the
dimension grading of the ambient Cartier cycle. -/
theorem supportedFiberFundamentalPointCycle_eq_gradedCartier
    {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (g : Y ⟶ OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (d : ℕ) (x : Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint g (d + 1))
    (p : supportScheme (irreducibleSetEquivPoints.symm x.1) ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : S) [IsClosedImmersion (p.fiberι s)] (b : Γ(Y, ⊤))
    (hb : (supportInclusion (irreducibleSetEquivPoints.symm x.1)).appTop b ≠ 0)
    (hrange : Set.range (p.fiberι s) = ((supportScheme (irreducibleSetEquivPoints.symm x.1)).basicOpen
      ((supportInclusion (irreducibleSetEquivPoints.symm x.1)).appTop b) :
      Set (supportScheme (irreducibleSetEquivPoints.symm x.1)))ᶜ)
    (hlocal : ∀ z : p.fiber s, ∃ (U : (supportScheme (irreducibleSetEquivPoints.symm x.1)).Opens),
      IsAffineOpen U ∧ p.fiberι s z ∈ U ∧ RingHom.ker ((p.fiberι s).app U).hom =
        Ideal.span {(supportScheme (irreducibleSetEquivPoints.symm x.1)).presheaf.map
          (homOfLE (show U ≤ ⊤ from le_top)).op ((supportInclusion (irreducibleSetEquivPoints.symm x.1)).appTop b)}) :
    Graded.GlobalSpecialization.BundleCycles.schemeDimensionCycleInclusion g d
      (Principal.CartierFiber.BundleCycles.principalCartierGradedCycle b g d x) =
    Finsupp.mapDomain (supportInclusion (irreducibleSetEquivPoints.symm x.1))
      (FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle p s) := by
  rw [supportedFiberFundamentalPointCycle_eq_cartier _ p s b hb hrange hlocal]
  exact Graded.GlobalSpecialization.BundleCycles.schemeGradedPrincipalDivisor_push g d
    (irreducibleSetEquivPoints.symm x.1) x.2 _

#print axioms supportedFiberFundamentalPointCycle_eq_gradedCartier

/-- The intrinsic fundamental cycle on a scheme fiber, before applying
its closed immersion into the total space. -/
def fiberFundamentalCycleOnFiber {V : Scheme.{0}} (p : V ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : S) : p.fiber s →₀ ℚ := by
  let := (NoetherianSpace.finite_irreducibleComponents (α := p.fiber s)).fintype
  exact ∑ C : irreducibleComponents (p.fiber s), Finsupp.single (componentPoint (p.fiber s) C)
    ((Module.length ((p.fiber s).presheaf.stalk (componentPoint (p.fiber s) C))
      ((p.fiber s).presheaf.stalk (componentPoint (p.fiber s) C))).toNat : ℚ)

theorem fiberFundamentalCycleOnFiber_push {V : Scheme.{0}} (p : V ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : S) : Finsupp.mapDomain (p.fiberι s) (fiberFundamentalCycleOnFiber p s) =
    FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle p s := by
  rw [fiberFundamentalCycleOnFiber, FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle,
    Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]

/-- With the scheme-theoretic factorization into the ambient cut, the
graded Cartier fiber cycle itself gives the pushforward of the intrinsic
scheme-fiber fundamental cycle. The ambient comparison is supplied by
`supportedFiberFundamentalPointCycle_eq_gradedCartier`. -/
theorem principalCartierFiberCycle_eq_fiberFundamental
    {Y F : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (j : F ⟶ Y) [IsClosedImmersion j] (b : Γ(Y, ⊤)) (hzero : Set.range j = (Y.basicOpen b : Set Y)ᶜ)
    (g : Y ⟶ OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase) [LocallyOfFiniteType g]
    (d : ℕ) (x : Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint g (d + 1))
    (p : supportScheme (irreducibleSetEquivPoints.symm x.1) ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : S) (u : p.fiber s ⟶ F)
    (hu : u ≫ j = p.fiberι s ≫ supportInclusion (irreducibleSetEquivPoints.symm x.1))
    (hambient : Graded.GlobalSpecialization.BundleCycles.schemeDimensionCycleInclusion g d
      (Principal.CartierFiber.BundleCycles.principalCartierGradedCycle b g d x) =
      Finsupp.mapDomain (supportInclusion (irreducibleSetEquivPoints.symm x.1))
        (FiberFundamentalCycle.BundleCycles.fiberFundamentalPointCycle p s)) :
    Graded.GlobalSpecialization.BundleCycles.schemeDimensionCycleInclusion (j ≫ g) d
      (Principal.CartierFiber.BundleCycles.principalCartierFiberCycle j b g d x) =
      Finsupp.mapDomain u (fiberFundamentalCycleOnFiber p s) := by
  apply Finsupp.mapDomain_injective j.isClosedEmbedding.injective
  rw [← Closed.CyclePushforward.BundleCycles.closedDimensionCyclePushforward_forget,
    Principal.CartierFiber.BundleCycles.principalCartierFiberCycle_push j b g hzero, hambient,
    ← fiberFundamentalCycleOnFiber_push, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rw [show j ∘ u = supportInclusion (irreducibleSetEquivPoints.symm x.1) ∘ (p.fiberι s) from
    congrArg (fun (v : p.fiber s ⟶ Y) => (v : p.fiber s → Y)) hu]

#print axioms principalCartierFiberCycle_eq_fiberFundamental

end

end Mumford.CartierFiberFundamentalCycle
