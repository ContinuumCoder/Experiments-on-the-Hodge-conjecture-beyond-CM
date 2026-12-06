import MumfordUpstream.FiniteFieldValuedPoint
import OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage

/-! A finite field-valued point above a given scheme point detects a
finite residue extension at its image. Its scheme-theoretic image is integral. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem ringHom_finite_of_comp_injective {K E L : Type}
    [Field K] [Field E] [Field L] (f : K →+* E) (g : E →+* L)
    (h : (g.comp f).Finite) : f.Finite := by
  let : Algebra K E := f.toAlgebra
  let : Algebra K L := (g.comp f).toAlgebra
  let : FiniteDimensional K L := RingHom.finite_algebraMap.mp h
  let gₗ : E →ₗ[K] L :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun k x => show g (f k * x) = g (f k) * g x from map_mul g _ _ }
  exact RingHom.finite_algebraMap.mpr (FiniteDimensional.of_injective gₗ g.injective)

/-- The image of a finite field-valued point has finite residue degree
over the specified point in the target. -/
theorem finite_residueFieldMap_of_finiteExtension_point {T X : Scheme}
    (f : T ⟶ X) (y : X) {K : Type} [Field K] (e : X.residueField y →+* K)
    (a : Spec (.of K) ⟶ T) (he : e.Finite)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecResidueField y) :
    f (a (closedPoint K)) = y ∧ (f.residueFieldMap (a (closedPoint K))).hom.Finite := by
  let t := a (closedPoint K)
  have hEval := congrArg (fun m : Spec (.of K) ⟶ X => m (closedPoint K)) ha
  change f t = X.fromSpecResidueField y (Spec.map (CommRingCat.ofHom e) (closedPoint K)) at hEval
  rw [Scheme.fromSpecResidueField_apply] at hEval
  refine ⟨hEval, ?_⟩
  let g := T.descResidueField (Scheme.stalkClosedPointTo a)
  have hg : Spec.map g ≫ T.fromSpecResidueField t = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T a
  let q := (X.residueFieldCongr hEval).hom
  have h₁ : Spec.map (f.residueFieldMap t ≫ g) ≫ X.fromSpecResidueField (f t) = a ≫ f := by
    rw [Spec.map_comp, Category.assoc, f.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, hg]
  have h₂ : Spec.map (q ≫ CommRingCat.ofHom e) ≫ X.fromSpecResidueField (f t) = a ≫ f := by
    rw [Spec.map_comp, Category.assoc, X.residueFieldCongr_fromSpecResidueField hEval]
    exact ha.symm
  have hComp : f.residueFieldMap t ≫ g = q ≫ CommRingCat.ofHom e := by
    rw [← Spec.map_inj, ← cancel_mono (X.fromSpecResidueField (f t))]
    exact h₁.trans h₂.symm
  have hq : q.hom.Finite := RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso q).2
  have heq : (e.comp q.hom).Finite := he.comp hq
  have hRing := congrArg CommRingCat.Hom.hom hComp
  change g.hom.comp (f.residueFieldMap t).hom = e.comp q.hom at hRing
  apply ringHom_finite_of_comp_injective (f.residueFieldMap t).hom g.hom
  rwa [hRing]

/-- Taking the actual scheme-theoretic image of a finite extension point
gives an integral closed subscheme whose generic point has finite degree
over the generic point of the target. -/
theorem exists_integral_closed_parameter_of_finiteExtension_point {T X : Scheme}
    [IsIntegral X] (f : T ⟶ X) {K : Type} [Field K]
    (e : X.residueField (genericPoint X) →+* K) (a : Spec (.of K) ⟶ T) (he : e.Finite)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecResidueField (genericPoint X)) :
    ∃ (S : Scheme) (j : S ⟶ T) (_ : IsIntegral S), IsClosedImmersion j ∧
      (j ≫ f) (genericPoint S) = genericPoint X ∧
      ((j ≫ f).residueFieldMap (genericPoint S)).hom.Finite := by
  let S := a.image
  let j := a.imageι
  let b := a.toImage
  let : IsIntegral S :=
    OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral a
  have hRange : Set.range b = {b (closedPoint K)} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg b (Subsingleton.elim w (closedPoint K)))
    · rintro hx
      exact ⟨closedPoint K, (Set.mem_singleton_iff.mp hx).symm⟩
  have hGen : IsGenericPoint (b (closedPoint K)) Set.univ := by
    change closure ({b (closedPoint K)} : Set S) = Set.univ
    rw [← hRange]
    exact b.denseRange.closure_eq
  have hb : b (closedPoint K) = genericPoint S := hGen.eq (genericPoint_spec S)
  have hMap : b ≫ (j ≫ f) = Spec.map (CommRingCat.ofHom e) ≫
      X.fromSpecResidueField (genericPoint X) := by
    rw [← Category.assoc, a.toImage_imageι]
    exact ha
  have hFinite := finite_residueFieldMap_of_finiteExtension_point
    (j ≫ f) (genericPoint X) e b he hMap
  rw [hb] at hFinite
  exact ⟨S, j, inferInstance, inferInstance, hFinite⟩

#print axioms finite_residueFieldMap_of_finiteExtension_point
#print axioms exists_integral_closed_parameter_of_finiteExtension_point

end
end Mumford.Betti
