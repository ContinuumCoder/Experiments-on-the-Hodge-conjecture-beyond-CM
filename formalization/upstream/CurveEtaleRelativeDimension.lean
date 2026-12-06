import MumfordUpstream.CurveRelativeProductSmoothOpen
import OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Smooth compactifications of the actual finite étale relative product
have the same dimension as the family total space. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open Mumford.Betti

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev dim {T : Scheme.{0}} [IsIntegral T] (f : T ⟶ ProjectiveSpace.complexBase) :=
  TranscendenceDimension.schemeTranscendenceDimension f

/-- At the generic point, a dominant quasi-finite morphism induces a
finite extension of the actual function fields. -/
theorem schemeTranscendenceDimension_quasiFinite {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (v : Y ⟶ ProjectiveSpace.complexBase) (hη : f (genericPoint X) = genericPoint Y)
    [LocallyQuasiFinite f] : dim (f ≫ v) = dim v := by
  let a := genericFieldMap f hη
  let := FunctionFieldScalar.functionFieldScalarAlgebra v
  let := FunctionFieldScalar.functionFieldScalarAlgebra (f ≫ v)
  let := a.hom.toAlgebra
  let : IsScalarTower ℂ Y.functionField X.functionField := IsScalarTower.of_algHom (genericFieldAlgHom f hη v)
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm)
  have he : e.hom.hom.QuasiFinite := RingHom.QuasiFinite.of_finite
    (RingHom.Finite.of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2)
  have ha : a.hom.QuasiFinite := (f.quasiFiniteAt (genericPoint X)).comp he
  let : Algebra.QuasiFinite Y.functionField X.functionField :=
    RingHom.quasiFinite_algebraMap.mp ha
  let : Module.Finite Y.functionField X.functionField := Module.Finite.of_quasiFinite
  have h := trdeg_add_eq ℂ Y.functionField (A := X.functionField)
  have hzero : Algebra.trdeg Y.functionField X.functionField = 0 :=
    trdeg_eq_zero_iff.mpr inferInstance
  rw [hzero, add_zero] at h
  exact congrArg Cardinal.toNat h.symm

/-- An integral nonempty étale open over a smooth projective total space
has exactly its dimension, as does any smooth proper model preserving it. -/
theorem compactEtaleOpen_dimension {U : CS} [IsIntegral U.left] {R X : Variety}
    {V : X.toOver.left.Opens} (j : U ⟶ R.toOver) [IsOpenImmersion j.left]
    (u : U ⟶ openSchemeOver X.toOver V) [Etale u.left] [IsFinite u.left] :
    R.complexDimension = X.complexDimension := by
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral R.toOver.left := R.property
  let f := u ≫ openSchemeInclusion X.toOver V
  let : Etale f.left := inferInstanceAs (Etale (u.left ≫ V.ι))
  let : LocallyQuasiFinite f.left := inferInstanceAs (LocallyQuasiFinite (u.left ≫ V.ι))
  have hop : IsOpenMap f.left := f.left.isOpenMap
  have hr : (Set.range f.left).Nonempty := Set.range_nonempty f.left
  have hd : DenseRange f.left := by
    change Dense (Set.range f.left)
    simpa only [Set.image_univ] using (hop _ isOpen_univ).dense (by simpa only [Set.image_univ] using hr)
  have hη : f.left (genericPoint U.left) = genericPoint X.toOver.left := by
    apply IsGenericPoint.eq _ (genericPoint_spec X.toOver.left)
    simpa only [Set.image_univ, hd.closure_range] using (genericPoint_spec U.left).image f.left.continuous
  have hs := schemeTranscendenceDimension_quasiFinite f.left X.toOver.hom hη
  rw [f.w] at hs
  have hj := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left R.toOver.hom
  rw [j.w] at hj
  exact R.complexDimension_eq_transcendenceDimension.trans (hj.symm.trans (hs.trans
    X.complexDimension_eq_transcendenceDimension.symm))

#print axioms schemeTranscendenceDimension_quasiFinite
#print axioms compactEtaleOpen_dimension

end
end MumfordUpstream.CurveSmoothRelativeProductModel
