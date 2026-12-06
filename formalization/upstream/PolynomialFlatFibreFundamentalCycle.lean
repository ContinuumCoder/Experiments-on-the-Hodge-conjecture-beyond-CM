import MumfordUpstream.PolynomialFlatFibreCycleCoefficients
import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.CartierFiber
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Closed.PointClosureDimension

/-! Principal intersection of the native fundamental cycle of a flat
closed family is the native fundamental cycle of its scheme fibre. -/

namespace MumfordUpstream.PolynomialFlatFibreFundamentalCycle

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFibrePrincipalOpen MumfordUpstream.PolynomialFlatFibreStalk
open MumfordUpstream.PolynomialFlatFibreCycleCoefficients
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped Polynomial Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Line := Spec (.of ℂ[X])
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev grade {V : Scheme} (f : V ⟶ ProjectiveSpace.complexBase) (z : V) :=
  SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm z) f

private theorem exists_component_specializes {Y : Scheme} (y : Y) :
    ∃ C : irreducibleComponents Y, componentGenericPoint Y C ⤳ y := by
  let C : irreducibleComponents Y :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  refine ⟨C, ?_⟩
  rw [specializes_iff_mem_closure,
    show closure {componentGenericPoint Y C} = C.val from
      C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)]
  exact mem_irreducibleComponent

private theorem component_generic_injective (Y : Scheme) :
    Function.Injective (componentGenericPoint Y) := by
  intro C D h
  apply Subtype.ext
  exact (C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)).symm.trans
    ((congrArg (fun x : Y => closure {x}) h).trans
      (D.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ D.property)))

private theorem exists_component_of_iso {Y Z : Scheme} (e : Y ≅ Z)
    (C : irreducibleComponents Y) :
    ∃ D : irreducibleComponents Z, e.hom (componentGenericPoint Y C) = componentGenericPoint Z D := by
  obtain ⟨D, hD⟩ := exists_component_specializes (e.hom (componentGenericPoint Y C))
  have he := hD.map e.inv.continuous
  have hinv (y : Y) : e.inv (e.hom y) = y :=
    congrArg (fun q : Y ⟶ Y => q y) e.hom_inv_id
  rw [hinv] at he
  have heq := eq_componentGenericPoint_of_specializes C he
  have hhom (z : Z) : e.hom (e.inv z) = z :=
    congrArg (fun q : Z ⟶ Z => q z) e.inv_hom_id
  exact ⟨D, (congrArg e.hom heq).symm.trans (hhom _)⟩

variable {X F : CS} [IsIntegral X.left] [IsNoetherian X.left]
  (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
  (f : X.left ⟶ Line) [Flat f] [Flat (I.subschemeι ≫ f)]
  {c : ℂ} (i : F ⟶ X) (h : IsPullback i.left F.hom f (evalPoint c))

private abbrev J := I.comap i.left
private abbrev k := ((J I i).subschemeι)

omit [IsIntegral X.left] [AlgebraicGeometry.IsNoetherian X.left]
  [AlgebraicGeometry.IsNoetherian I.subscheme] in
private theorem comap_fibre_iso_fac :
    (I.comapIso i.left).hom ≫ pullback.snd i.left I.subschemeι ≫ I.subschemeι =
      (k I i) ≫ i.left := by
  rw [← pullback.condition, I.comapIso_hom_fst_assoc]

include h in
theorem fibre_multiplicity_comap [IsNoetherian (J I i).subscheme]
    (C : irreducibleComponents (J I i).subscheme) :
    letI := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
    let z := i.left (componentPoint F (J I i) C)
    componentMultiplicity F (J I i) C =
      ∑ D : irreducibleComponents I.subscheme, componentMultiplicity X I D *
      Principal.CartierCycle.BundleCycles.principalCartierPointCycle (f.appTop (equation c))
        (totalSupport I.subschemeι D) z := by
  classical
  let := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  let e := I.comapIso i.left
  let x := componentGenericPoint (J I i).subscheme C
  obtain ⟨D, hD⟩ := exists_component_of_iso e C
  have he := congrArg
    (fun k : (J I i).subscheme ⟶ X.left => k x) (comap_fibre_iso_fac I i)
  change I.subschemeι (pullback.snd i.left I.subschemeι (e.hom x)) =
    i.left (componentPoint F (J I i) C) at he
  rw [hD] at he
  have hμ := ClosedStalkComponentLength.length_self_ringEquiv
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  change Module.length
    ((pullback i.left I.subschemeι : Scheme).presheaf.stalk (e.hom x))
    ((pullback i.left I.subschemeι : Scheme).presheaf.stalk (e.hom x)) =
      Module.length ((J I i).subscheme.presheaf.stalk x) ((J I i).subscheme.presheaf.stalk x) at hμ
  rw [hD] at hμ
  have hμ' : multiplicity D = componentMultiplicity F (J I i) C :=
    congrArg (fun n : ℕ∞ => (n.toNat : ℚ)) hμ
  have htot := fibre_multiplicity I.subschemeι h D
  change multiplicity D = _ at htot
  rw [hμ', he] at htot
  simp_rw [cartier_coefficient]
  exact htot

omit [IsIntegral X.left] [AlgebraicGeometry.IsNoetherian X.left]
  [AlgebraicGeometry.IsNoetherian I.subscheme] in
private theorem mem_range_comap {z : F.left} (hz : i.left z ∈ Set.range I.subschemeι) :
    z ∈ Set.range (k I i) := by
  have hmem : z ∈ Set.range (pullback.fst i.left I.subschemeι) := by
    rw [Scheme.Pullback.range_fst]
    exact hz
  obtain ⟨w, hw⟩ := hmem
  have he := I.comapIso_hom_fst (f := i.left)
  exact ⟨(I.comapIso i.left).inv w, by
    rw [← show (I.comapIso i.left).hom ≫ pullback.fst i.left I.subschemeι = k I i from he]
    change (pullback.fst i.left I.subschemeι) ((I.comapIso i.left).hom ((I.comapIso i.left).inv w)) = z
    rw [show (I.comapIso i.left).hom ((I.comapIso i.left).inv w) = w from
      congrArg (fun s : (pullback i.left I.subschemeι : Scheme) ⟶ _ => s w) (I.comapIso i.left).inv_hom_id]
    exact hw⟩

variable [IsNoetherian F.left] [IsNoetherian (J I i).subscheme]
variable [IsClosedImmersion i.left] [LocallyOfFiniteType X.hom]

def principalFibreCycle (s : Γ(X.left, ⊤)) (d : ℕ)
    (x : SchemeDimensionCyclePoint X.hom (d + 1)) : SchemeDimensionCyclePoint F.hom d →₀ ℚ :=
  DimensionChow.BundleCycles.dimensionCycleTransport i.w d
    (Principal.CartierFiber.BundleCycles.principalCartierFiberCycle i.left s X.hom d x)

private theorem dimensionCycleTransport_apply {V : Scheme} {f g : V ⟶ ProjectiveSpace.complexBase}
    (h : f = g) (d : ℕ) (c : SchemeDimensionCyclePoint f d →₀ ℚ)
    (x : SchemeDimensionCyclePoint g d) (y : SchemeDimensionCyclePoint f d) (he : x.val = y.val) :
    DimensionChow.BundleCycles.dimensionCycleTransport h d c x = c y := by
  subst g
  have hxy : x = y := Subtype.ext he
  subst y
  rfl

omit [IsIntegral X.left] [AlgebraicGeometry.IsNoetherian F.left] [LocallyOfFiniteType X.hom] in
theorem principalFibreCycle_apply (s : Γ(X.left, ⊤)) (d : ℕ)
    (x : SchemeDimensionCyclePoint X.hom (d + 1)) (z : SchemeDimensionCyclePoint F.hom d) :
    principalFibreCycle i s d x z =
      Principal.CartierFiber.BundleCycles.principalCartierGradedCycle s X.hom d x
        ⟨i.left z.val, (Closed.PointClosureDimension.dimension i.left X.hom z.val).symm.trans
          ((congrArg (fun g => grade g z.val) i.w).trans z.property)⟩ := by
  let w : SchemeDimensionCyclePoint (i.left ≫ X.hom) d :=
    ⟨z.val, (congrArg (fun g => grade g z.val) i.w).trans z.property⟩
  exact dimensionCycleTransport_apply i.w d
    (Principal.CartierFiber.BundleCycles.principalCartierFiberCycle i.left s X.hom d x) z w rfl

omit [AlgebraicGeometry.IsNoetherian F.left] in
include h in
/-- Intersecting the dimension-`d+1` part of the family cycle with the
principal fibre gives the dimension-`d` part of the actual fibre cycle. -/
theorem principal_fibre_cycle (d : ℕ)
    (hd : ∀ C : irreducibleComponents (J I i).subscheme, grade F.hom (componentPoint F (J I i) C) ≤ d) :
    Finsupp.linearCombination ℚ (principalFibreCycle i (f.appTop (equation c)) d)
      (subschemeCycle X I (d + 1)) =
      subschemeCycle F (J I i) d := by
  classical
  let := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  let := (NoetherianSpace.finite_irreducibleComponents (α := (J I i).subscheme)).fintype
  ext z
  let z' : SchemeDimensionCyclePoint X.hom d :=
    ⟨i.left z.val, (Closed.PointClosureDimension.dimension i.left X.hom z.val).symm.trans
      ((congrArg (fun g => grade g z.val) i.w).trans z.property)⟩
  have hz' : z'.val = i.left z.val := rfl
  have hsum :
      Finsupp.linearCombination ℚ (principalFibreCycle i (f.appTop (equation c)) d)
        (subschemeCycle X I (d + 1)) z =
      ∑ D : irreducibleComponents I.subscheme, componentMultiplicity X I D *
        Principal.CartierCycle.BundleCycles.principalCartierPointCycle (f.appTop (equation c))
          (totalSupport I.subschemeι D) (i.left z.val) := by
    unfold subschemeCycle
    rw [map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro D _
    unfold componentCycle
    split_ifs with hD
    · rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
      apply congrArg (componentMultiplicity X I D * ·)
      rw [principalFibreCycle_apply]
      change Principal.CartierFiber.BundleCycles.principalCartierGradedCycle (f.appTop (equation c)) X.hom d
        ⟨componentPoint X I D, hD⟩ z' = _
      rw [← Open.CycleRestriction.BundleCycles.schemeDimensionCycleInclusion_apply X.hom d _ z']
      exact congrArg (fun v : X.left →₀ ℚ => v (i.left z.val))
        (schemeGradedPrincipalDivisor_push X.hom d (totalSupport I.subschemeι D) hD
          (Principal.CartierCycle.BundleCycles.supportRegularFunction
            (f.appTop (equation c)) (totalSupport I.subschemeι D)))
    · rw [map_zero, Finsupp.zero_apply]
      symm
      refine mul_eq_zero_of_right _ (by
        by_contra hn
        apply hD
        have hh := cartier_coefficient_dimension f X.hom c (totalSupport I.subschemeι D) (i.left z.val) hn
        rw [← hz', z'.property] at hh
        exact hh.symm)
  rw [hsum, subschemeCycle_apply]
  by_cases hz : z.val ∈ Set.range (k I i)
  · obtain ⟨w, hw⟩ := hz
    obtain ⟨C, hC⟩ := exists_component_specializes w
    have hC' := hC.map (k I i).continuous
    change componentPoint F (J I i) C ⤳ (k I i) w at hC'
    rw [hw] at hC'
    have hpt : componentPoint F (J I i) C = z.val := by
      by_contra hn
      have hs := (specializes_iff_closure_subset.mp hC')
      have hs' : irreducibleSetEquivPoints.symm z.val <
          irreducibleSetEquivPoints.symm (componentPoint F (J I i) C) := by
        refine lt_of_le_of_ne hs ?_
        exact fun he => hn (irreducibleSetEquivPoints.symm.injective he).symm
      let : LocallyOfFiniteType F.hom := by rw [← i.w]; infer_instance
      have hh := SupportDimensionDrop.supportTranscendenceDimension_strictMono F.hom hs'
      exact (not_lt_of_ge (hd C)) (z.property ▸ hh)
    have hinj : Function.Injective (componentPoint F (J I i)) :=
      (k I i).isClosedEmbedding.injective.comp (component_generic_injective _)
    rw [Finset.sum_eq_single C]
    · rw [ite_eq_left hpt, ← hpt]
      exact (fibre_multiplicity_comap I f i h C).symm
    · intro D _ hDC
      exact ite_eq_right fun he => hDC (hinj (he.trans hpt.symm))
    · exact fun h => (h (Finset.mem_univ C)).elim
  · have hR : (∑ C : irreducibleComponents (J I i).subscheme,
        if componentPoint F (J I i) C = z.val then componentMultiplicity F (J I i) C else 0) = 0 :=
      Finset.sum_eq_zero fun C _ => ite_eq_right fun hC => hz ⟨componentGenericPoint _ C, hC⟩
    rw [hR]
    apply Finset.sum_eq_zero
    intro D _
    refine mul_eq_zero_of_right _ ?_
    by_contra hn
    apply hz
    apply mem_range_comap I i
    let W := totalSupport I.subschemeι D
    have hzW : i.left z.val ∈ (W : Set X.left) := by
      by_contra hnW
      apply hn
      rw [cartier_coefficient, GlobalParameterSum.Weights.weight, dite_eq_right hnW]
    have hsub : ({componentPoint X I D} : Set X.left) ⊆ Set.range I.subschemeι :=
      Set.singleton_subset_iff.mpr ⟨componentGenericPoint _ D, rfl⟩
    exact closure_minimal hsub I.subschemeι.isClosedEmbedding.isClosed_range hzW

#print axioms fibre_multiplicity_comap
#print axioms principal_fibre_cycle

end
end MumfordUpstream.PolynomialFlatFibreFundamentalCycle
