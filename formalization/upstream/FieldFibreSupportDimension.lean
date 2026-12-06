import MumfordUpstream.PointClosureResidueDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace MumfordUpstream.FibreSupportDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The residue field of the spectrum of a field is that same field. -/
def fieldSpecResidueIso {L : Type} [Field L] (x : Spec (.of L)) :
    (Spec (.of L)).residueField x ≅ CommRingCat.of L :=
  let := x.isPrime
  Scheme.Spec.residueFieldIso (.of L) x ≪≫
    (Ideal.algEquivResidueFieldOfField x.asIdeal).symm.toRingEquiv.toCommRingCatIso

theorem fieldSpecResidueIso_inv_eq {L : Type} [Field L] (x : Spec (.of L)) :
    (fieldSpecResidueIso x).inv =
      (Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).Γevaluation x := by
  let := x.isPrime
  have hm : (Ideal.algEquivResidueFieldOfField x.asIdeal).toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap L x.asIdeal.ResidueField) := by
    ext a
    simp [Ideal.algEquivResidueFieldOfField_apply]
  change (Ideal.algEquivResidueFieldOfField x.asIdeal).toRingEquiv.toCommRingCatIso.hom ≫
    (Scheme.Spec.residueFieldIso (.of L) x).inv = _
  rw [hm]
  exact Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of L) x

/-- Under the canonical identification of the residue field of
\(\operatorname{Spec} L\) with \(L\), the scalar map is the original
map \(K \to L\). -/
theorem residueScalarArrow_spec_map {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (x : Spec (.of L)) :
    residueScalarArrow (Spec.map (CommRingCat.ofHom φ)) x ≫
      (fieldSpecResidueIso x).hom = CommRingCat.ofHom φ := by
  have hΓ : (Spec (.of L)).Γevaluation x ≫ (fieldSpecResidueIso x).hom =
      (Scheme.ΓSpecIso (.of L)).hom := by
    calc
      _ = (Scheme.ΓSpecIso (.of L)).hom ≫
          (((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).Γevaluation x) ≫
            (fieldSpecResidueIso x).hom) := by simp [← Category.assoc]
      _ = _ := by rw [← fieldSpecResidueIso_inv_eq, Iso.inv_hom_id, Category.comp_id]
  rw [residueScalarArrow, Category.assoc, Category.assoc, hΓ,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- A field-valued point with surjective stalk maps carries exactly the
transcendence degree of the extension defining it over the ground field. -/
theorem residueTrdeg_eq_of_field_preimmersion {K L : Type} [Field K] [Field L] {X : Scheme}
    (f : X ⟶ Spec (.of K)) (i : Spec (.of L) ⟶ X) [SurjectiveOnStalks i]
    (φ : K →+* L) (hi : i ≫ f = Spec.map (CommRingCat.ofHom φ)) (x : Spec (.of L)) :
    letI := residueScalarAlgebra f (i x)
    letI := φ.toAlgebra
    Algebra.trdeg K (X.residueField (i x)) = Algebra.trdeg K L := by
  let := residueScalarAlgebra f (i x)
  let := residueScalarAlgebra (i ≫ f) x
  let := φ.toAlgebra
  have hspec (g : Spec (.of L) ⟶ Spec (.of K))
      (hg : g = Spec.map (CommRingCat.ofHom φ)) :
      letI := residueScalarAlgebra g x
      Algebra.trdeg K ((Spec (.of L)).residueField x) = Algebra.trdeg K L := by
    subst g
    let := residueScalarAlgebra (Spec.map (CommRingCat.ofHom φ)) x
    let e : ((Spec (.of L)).residueField x) ≃ₐ[K] L :=
      { (fieldSpecResidueIso x).commRingCatIsoToRingEquiv with
        commutes' := fun a => ?_ }
    · exact e.trdeg_eq
    exact congrArg (fun r : CommRingCat.of K ⟶ CommRingCat.of L => r a)
      (residueScalarArrow_spec_map φ x)
  exact (residueAlgebraEquivOfSurjectiveOnStalks i f x).trdeg_eq.trans
    (hspec (i ≫ f) hi)

/-- A residue-field transcendence-degree bound follows from the actual
Cartesian fibre at the image point and its genuine irreducible supports. -/
theorem residueTrdeg_le_of_cartesian_field_fibre {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (i : Z ⟶ X) (p : Z ⟶ Spec (Y.residueField (f x)))
    (hPb : IsPullback p i (Y.fromSpecResidueField (f x)) f) (n : ℕ)
    (hbound : ∀ W : IrreducibleCloseds Z, SupportDimension.supportTranscendenceDimension W p ≤ n) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.trdeg (Y.residueField (f x)) (X.residueField x) ≤ (n : Cardinal) := by
  let φ := f.residueFieldMap x
  let := φ.hom.toAlgebra
  let t := hPb.lift (Spec.map φ) (X.fromSpecResidueField x)
    (f.SpecMap_residueFieldMap_fromSpecResidueField x)
  have htP : t ≫ p = Spec.map φ := hPb.lift_fst _ _ _
  have htI : t ≫ i = X.fromSpecResidueField x := hPb.lift_snd _ _ _
  let : IsPreimmersion i := MorphismProperty.of_isPullback (P := @IsPreimmersion)
    hPb inferInstance
  let : IsPreimmersion (t ≫ i) := htI ▸ inferInstanceAs (IsPreimmersion (X.fromSpecResidueField x))
  let : IsPreimmersion t := IsPreimmersion.of_comp t i
  let : LocallyOfFiniteType p := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    hPb.flip inferInstance
  let z := t (IsLocalRing.closedPoint (X.residueField x))
  let W := irreducibleSetEquivPoints.symm z
  have hz : reducedSupportι W (genericPoint (reducedSupportScheme W)) = z :=
    (reducedSupport_genericPoint_eq W).trans (irreducibleSetEquivPoints.apply_symm_apply z)
  let := residueScalarAlgebra p z
  have hdim := supportTranscendenceDimension_cast_eq_residueTrdeg p W z hz
  have hid := residueTrdeg_eq_of_field_preimmersion p t φ.hom htP
    (IsLocalRing.closedPoint (X.residueField x))
  exact (hdim.trans hid).symm.trans_le (Nat.cast_le.mpr (hbound W))

/-- Uniform bounds on the dimensions of the actual residue-field
fibres give a bound upon adding the dimension of the integral base. -/
theorem supportTranscendenceDimension_le_add_of_residue_fibres
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g]
    (m n : ℕ) (hBase : TranscendenceDimension.schemeTranscendenceDimension g ≤ m)
    (hFibres : ∀ y : Y,
      ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (p : Z ⟶ Spec (Y.residueField y)),
        IsPullback p i (Y.fromSpecResidueField y) f ∧
          ∀ W : IrreducibleCloseds Z, SupportDimension.supportTranscendenceDimension W p ≤ n) :
    ∀ W : IrreducibleCloseds X, SupportDimension.supportTranscendenceDimension W (f ≫ g) ≤ m + n := by
  intro W
  let x := irreducibleSetEquivPoints W
  let y := f x
  let A := Y.residueField y
  let B := X.residueField x
  let : Algebra K A := residueScalarAlgebra g y
  let : Algebra A B := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra K B := residueScalarAlgebra (f ≫ g) x
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (residueScalarArrow_comp f g x))
  let S := irreducibleSetEquivPoints.symm y
  have hy : reducedSupportι S (genericPoint (reducedSupportScheme S)) = y :=
    (reducedSupport_genericPoint_eq S).trans (irreducibleSetEquivPoints.apply_symm_apply y)
  have hY : Algebra.trdeg K A ≤ (m : Cardinal) :=
    (supportTranscendenceDimension_cast_eq_residueTrdeg g S y hy).symm.trans_le
      (Nat.cast_le.mpr ((SupportDimension.supportTranscendenceDimension_le S g).trans hBase))
  obtain ⟨Z, i, p, hPb, hFibre⟩ := hFibres y
  have hR : Algebra.trdeg A B ≤ (n : Cardinal) :=
    residueTrdeg_le_of_cartesian_field_fibre f x i p hPb n hFibre
  have hX : (SupportDimension.supportTranscendenceDimension W (f ≫ g) : Cardinal) =
      Algebra.trdeg K B := supportTranscendenceDimension_cast_eq_residueTrdeg (f ≫ g) W x
    (reducedSupport_genericPoint_eq W)
  apply (Nat.cast_le (α := Cardinal)).mp
  rw [Nat.cast_add, hX, ← trdeg_add_eq K A (A := B)]
  exact add_le_add hY hR

#print axioms residueTrdeg_le_of_cartesian_field_fibre
#print axioms supportTranscendenceDimension_le_add_of_residue_fibres

end

end MumfordUpstream.FibreSupportDimension
