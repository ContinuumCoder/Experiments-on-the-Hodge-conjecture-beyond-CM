import MumfordUpstream.CubicWitnessAffineSheafRealization
import MumfordUpstream.NativeSupportedSingularSheafComparison

/-! The supported realization of actual affine Cartier forms
commutes with all open restrictions in the pointed Newton chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.RelativeOpenDeRhamCone
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev V := Fin 5 → ℂ
private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℂ)

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  (p : ChartPolynomials) (f : Localization.Away p)
  (c : AffineCrossingData (Localization.Away f) ι)

/-- The genuine support cone restricts the original affine Cartier
logarithmic cochain by ordinary restriction of the complement form. -/
theorem newtonCrossingSheafToSupportCone_restrict
    {U U' : Opens (newtonSecondaryBasicOpen p f)} (h : U' ≤ U) :
    newtonCrossingSheafToSupportCone p f c U ≫
        (manifoldDeRhamConePresheaf V (newtonSecondaryBasicOpen p f)
          (newtonCrossingPuncturedOpen p f c)).map (homOfLE h).op =
      newtonCrossingSheafToSupportCone p f c U' := by
  let O := newtonCrossingPuncturedOpen p f c
  let hU : U ⊓ O ≤ U := inf_le_left
  let hU' : U' ⊓ O ≤ U' := inf_le_left
  let hO : U ⊓ O ≤ O := inf_le_right
  let hO' : U' ⊓ O ≤ O := inf_le_right
  let hPair : U' ⊓ O ≤ U ⊓ O := inf_le_inf_right O h
  let r := extend.map (OpenDeRham.openManifoldDeRhamRestrict V hU)
  let r' := extend.map (OpenDeRham.openManifoldDeRhamRestrict V hU')
  let a := extend.map (OpenDeRham.openManifoldDeRhamRestrict V h)
  let b := extend.map (OpenDeRham.openManifoldDeRhamRestrict V hPair)
  have hSq : r ≫ b = a ≫ r' := by
    simp only [r, r', a, b, ← Functor.map_comp, ← OpenDeRham.openManifoldDeRhamRestrict_comp]
  let k := CochainComplex.mappingCone.map r r' a b hSq
  have hInr : CochainComplex.mappingCone.inr r ≫ k =
      b ≫ CochainComplex.mappingCone.inr r' :=
    (CochainComplex.mappingCone.triangleMap r r' a b hSq).comm₂
  let l := newtonCrossingSheafRealization p f c ≫ (IntrinsicOpenDeRham.intrinsicOpenDeRhamIso V O).inv
  let y := OpenDeRham.openManifoldDeRhamRestrict V hO
  let y' := OpenDeRham.openManifoldDeRhamRestrict V hO'
  change (extend.map (l ≫ y) ≫ CochainComplex.mappingCone.inr r) ≫ k =
    extend.map (l ≫ y') ≫ CochainComplex.mappingCone.inr r'
  rw [Category.assoc,hInr, ← Category.assoc]
  change (extend.map (l ≫ y) ≫ extend.map (OpenDeRham.openManifoldDeRhamRestrict V hPair)) ≫ _ = _
  rw [← Functor.map_comp, Category.assoc l, ← OpenDeRham.openManifoldDeRhamRestrict_comp]

/-- On an affine chart the actual sections define a natural family
in the supported de Rham presheaf. -/
def newtonCrossingSheafToSupportPresheaf :
    (Functor.const ((Opens (newtonSecondaryBasicOpen p f))ᵒᵖ)).obj (extend.obj c.crossingSectionsComplex) ⟶
      manifoldDeRhamConePresheaf V (newtonSecondaryBasicOpen p f) (newtonCrossingPuncturedOpen p f c) where
  app U := newtonCrossingSheafToSupportCone p f c (unop U)
  naturality U U' i := by
    have hi : i = (homOfLE i.unop.le).op := Subsingleton.elim _ _
    rw [hi]
    exact (Category.id_comp _).trans (newtonCrossingSheafToSupportCone_restrict p f c i.unop.le).symm

#print axioms newtonCrossingSheafToSupportCone_restrict
#print axioms newtonCrossingSheafToSupportPresheaf

private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev Sh (X : TopCat.{0}) := X.Sheaf Coeff
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev OpenComplex (X : TopCat.{0}) := X.Presheaf (CochainComplex Coeff ℤ)

local instance supportedRestrictionSheafify (X : TopCat.{0}) : HasSheafify (J X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private def sheafModelMap {X : TopCat.{0}} {P Q : OpenComplex X} (a : P ⟶ Q) :
    sheafModel P ⟶ sheafModel Q :=
  ((presheafToSheaf (J X) Coeff).mapHomologicalComplex (.up ℤ)).map
    { f := fun n => Functor.whiskerRight a (HomologicalComplex.eval Coeff (.up ℤ) n)
      comm' := fun i j _ => NatTrans.ext (funext fun U => (a.app U).comm i j) }

/-- The pointed affine Cartier forms map to the literal supported
singular sheaf through the actual restriction cone and integration
comparison. This uses the same natural map on every open of the chart. -/
def newtonCrossingSheafToNativeSupportedBetti :
    letI : HasDerivedCategory.{1} (Sh (TopCat.of (newtonSecondaryBasicOpen p f))) := HasDerivedCategory.standard _
    (DerivedCategory.Q (C := Sh (TopCat.of (newtonSecondaryBasicOpen p f)))).obj
      (sheafModel ((Functor.const ((Opens (newtonSecondaryBasicOpen p f))ᵒᵖ)).obj
        (extend.obj c.crossingSectionsComplex))) ⟶
    (DerivedCategory.Q (C := Sh (TopCat.of (newtonSecondaryBasicOpen p f)))).obj
      (nativeSupportedShiftedComplex (X := TopCat.of (newtonSecondaryBasicOpen p f))
        (newtonCrossingPuncturedOpen p f c)) := by
  letI : HasDerivedCategory.{1} (Sh (TopCat.of (newtonSecondaryBasicOpen p f))) := HasDerivedCategory.standard _
  exact DerivedCategory.Q.map (sheafModelMap (newtonCrossingSheafToSupportPresheaf p f c)) ≫
    (manifoldSupportedDeRhamNativeBettiIso V (newtonSecondaryBasicOpen p f)
      (newtonCrossingPuncturedOpen p f c)).hom

#print axioms newtonCrossingSheafToNativeSupportedBetti

/-- The open on which the exceptional part of the crossing divisor
has been removed. -/
def newtonOffExceptionalOpen : Opens (newtonSecondaryBasicOpen p f) where
  carrier := {x | newtonSecondaryEvaluation p f c.t x ≠ 0}
  is_open' := isOpen_ne_fun (newtonSecondaryEvaluation p f c.t).continuous continuous_const

omit [LinearOrder ι] in
/-- On the exceptional complement the closed support of the cone is
the actual strict equation. -/
theorem newtonCrossingSupport_offExceptional (x : newtonOffExceptionalOpen p f c) :
    x.val ∉ newtonCrossingPuncturedOpen p f c ↔ newtonSecondaryEvaluation p f c.g x.val = 0 := by
  change ¬ (newtonSecondaryEvaluation p f (c.g*c.t) x.val ≠ 0) ↔
    newtonSecondaryEvaluation p f c.g x.val = 0
  rw [not_ne_iff, map_mul, ContinuousMap.mul_apply, mul_eq_zero]
  exact or_iff_left x.property

#print axioms newtonCrossingSupport_offExceptional

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
