import OAI.AlgebraicGeometry.Cycles.Functoriality.GenericEtale

/-!
# Finite étale multisections from a dominating Hilbert component

A closed point in the generic fiber gives a reduced integral closure in
the parameter scheme. Properness then gives an open over which this
closure is finite étale and surjective. The construction applies to a
dominating proper component of a relative Hilbert scheme.
-/

namespace Mumford.GenericMultisection

open CategoryTheory AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem closure_preimage_singleton {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsEmbedding f) (x : A) (hx : IsClosed ({x} : Set A)) :
    f ⁻¹' closure ({f x} : Set B) = {x} := by
  rw [← Set.image_singleton, ← hf.closure_eq_preimage_closure_image, hx.closure_eq]

private theorem stalk_formallyEtale_of_generic_fiber_singleton {A B : Scheme.{0}}
    [IsIntegral A] [IsIntegral B] (f : A ⟶ B) (g : B ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType f] (hη : f (genericPoint A) = genericPoint B)
    (hfiber : f ⁻¹' {genericPoint B} = {genericPoint A}) :
    (f.stalkMap (genericPoint A)).hom.FormallyEtale := by
  have hfinite : (f ⁻¹' {f (genericPoint A)}).Finite := by
    rw [hη, hfiber]
    exact Set.finite_singleton _
  have : Finite (f.fiber (f (genericPoint A))) :=
    (f.fiberHomeo (f (genericPoint A))).finite_iff.mpr hfinite
  have hqf := (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber (f := f)
    (x := genericPoint A)).mpr (isOpen_discrete _)
  let := OAI.AlgebraicGeometry.Foundations.Scheme.FunctionFieldScalar.functionFieldScalarAlgebra g
  let : CharZero B.functionField := Algebra.charZero_of_charZero ℂ B.functionField
  let k := FunctionFields.Construction.genericFieldMap f hη
  have hcomp : k.hom.QuasiFinite := by
    dsimp only [k, FunctionFields.Construction.genericFieldMap]
    rw [CommRingCat.hom_comp]
    exact hqf.comp (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso _).surjective))
  let := k.hom.toAlgebra
  let : Algebra.QuasiFinite B.functionField A.functionField := RingHom.quasiFinite_algebraMap.mp hcomp
  let : Module.Finite B.functionField A.functionField := Module.Finite.of_quasiFinite
  let : Algebra.IsSeparable B.functionField A.functionField := inferInstance
  have h : k.hom.FormallyEtale := Algebra.FormallyEtale.of_isSeparable _ _
  exact (EtaleLocus.Construction.formallyEtale_respectsIso.cancel_left_isIso
    (B.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom
    (f.stalkMap (genericPoint A))).mp h

/-- A proper morphism of complex schemes whose image contains the generic
point of an integral base admits a genuine finite étale multisection over
a nonempty Zariski open. The source is the reduced closure of a closed
point of the generic fiber. -/
theorem exists_finiteEtale_multisection {M S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S]
    (f : M ⟶ S) [IsProper f]
    (g : S ⟶ Spec (.of ℂ)) (hdom : genericPoint S ∈ Set.range f) :
    ∃ (T : IrreducibleCloseds M) (W : S.Opens), genericPoint S ∈ W ∧
      IsFinite ((reducedSupportι T ≫ f) ∣_ W) ∧ Etale ((reducedSupportι T ≫ f) ∣_ W) ∧
      Function.Surjective ((reducedSupportι T ≫ f) ∣_ W) := by
  let η := genericPoint S
  let i := f.fiberι η
  have hrange : Set.range i = f ⁻¹' {η} := f.range_fiberι η
  have hne : Nonempty (f.fiber η) := by
    obtain ⟨x, hx⟩ := hdom
    have h : x ∈ Set.range i := hrange.symm ▸ hx
    obtain ⟨y, _⟩ := h
    exact ⟨y⟩
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set (f.fiber η)))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  have hyClosed : IsClosed ({y} : Set (f.fiber η)) := hy
  let x : M := i y
  let T : IrreducibleCloseds M := irreducibleSetEquivPoints.symm x
  let ι := reducedSupportι T
  let a := ι ≫ f
  let : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian f
  let : LocallyOfFinitePresentation a := inferInstanceAs (LocallyOfFinitePresentation (reducedSupportι T ≫ f))
  have hx : f x = η := by
    have h := Set.mem_range_self (f := i) y
    rw [hrange] at h
    exact h
  have hι : ι (genericPoint (reducedSupportScheme T)) = x := by
    rw [reducedSupport_genericPoint_eq, OrderIso.apply_symm_apply]
  have hη : a (genericPoint (reducedSupportScheme T)) = genericPoint S := by
    change f (ι _) = η
    rw [hι, hx]
  have hsingle : a ⁻¹' {genericPoint S} = {genericPoint (reducedSupportScheme T)} := by
    ext u
    change f (ι u) = η ↔ u = genericPoint (reducedSupportScheme T)
    constructor
    · intro hu
      have hm : ι u ∈ Set.range i := hrange.symm ▸ hu
      obtain ⟨v, hv⟩ := hm
      have hc : i v ∈ closure ({x} : Set M) := by
        rw [hv]
        have h := Set.mem_range_self (f := ι) u
        rw [range_reducedSupportι] at h
        exact h
      have hc' : v ∈ i ⁻¹' closure ({i y} : Set M) := hc
      rw [closure_preimage_singleton (f.fiberι η).isEmbedding y hyClosed] at hc'
      have hvy : v = y := hc'
      apply (reducedSupportι T).isEmbedding.injective
      exact hv.symm.trans ((congrArg i hvy).trans hι.symm)
    · intro hu
      rw [hu, hι, hx]
  have hsurj : Function.Surjective a := by
    have hclosed : IsClosed (Set.range a) := by
      rw [← Set.image_univ]
      exact a.isClosedMap _ isClosed_univ
    intro s
    have hr : closure ({genericPoint S} : Set S) ⊆ Set.range a :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨_, hη⟩) hclosed
    have hs : s ∈ closure ({genericPoint S} : Set S) := by
      rw [(genericPoint_spec S).def]
      trivial
    exact hr hs
  obtain ⟨W, hW, hEt⟩ := GenericEtale.Construction.exists_etale_target_neighborhood a hη hsingle
    (stalk_formallyEtale_of_generic_fiber_singleton a g hη hsingle)
  let : Etale (a ∣_ W) := hEt
  let : LocallyQuasiFinite (a ∣_ W) := GenericEtale.Construction.etale_locallyQuasiFinite _
  refine ⟨T, W, hW, IsFinite.of_isProper_of_locallyQuasiFinite _, hEt, ?_⟩
  intro s
  obtain ⟨t, ht⟩ := hsurj (W.ι s)
  refine ⟨⟨t, ?_⟩, ?_⟩
  · change a t ∈ W
    rw [ht]
    exact s.property
  · apply W.ι.injective
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact ht

#print axioms exists_finiteEtale_multisection

end

end Mumford.GenericMultisection
