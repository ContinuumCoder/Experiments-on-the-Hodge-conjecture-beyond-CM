import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.FunctionFields

/-! The literal generic stalk extension of a finite étale map into an open. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonempty open map of integral schemes carries the generic point to the generic point. -/
theorem genericPoint_eq_of_isOpenMap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : IsOpenMap f) : f (genericPoint X) = genericPoint Y := by
  have hRange : IsOpen (Set.range f) := by
    rw [← Set.image_univ]
    exact hf _ isOpen_univ
  have hη : genericPoint Y ∈ Set.range f :=
    ((genericPoint_spec Y).mem_open_set_iff hRange).mpr ⟨f (genericPoint X), Set.mem_univ _, ⟨genericPoint X, rfl⟩⟩
  have hcl : closure (Set.range f) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec Y)]
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
  have hgen := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hcl] at hgen
  exact hgen.eq (genericPoint_spec Y)

/-- The actual generic point after a finite étale map and an open immersion. -/
theorem finiteEtaleOpen_genericPoint {X S Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ S) [Etale f] (j : S ⟶ Y) [IsOpenImmersion j] :
    (f ≫ j) (genericPoint X) = genericPoint Y := by
  let : Nonempty S := ⟨f (genericPoint X)⟩
  let : IsIntegral S := isIntegral_of_isOpenImmersion j
  exact congrArg j (genericPoint_eq_of_isOpenMap f f.isOpenMap) |>.trans
    (genericPoint_eq_of_isOpenImmersion j)

/-- A finite dominant map into a nonempty open induces a finite
function-field extension over the whole base. -/
theorem finiteOpen_functionField_finite {X S Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral S] [IsIntegral Y] (f : X ⟶ S) [IsFinite f]
    (j : S ⟶ Y) [IsOpenImmersion j]
    (hη : (f ≫ j) (genericPoint X) = genericPoint Y) :
    letI := (genericFieldMap (f ≫ j) hη).hom.toAlgebra
    Module.Finite Y.functionField X.functionField := by
  let hj := genericPoint_eq_of_isOpenImmersion j
  let hf : f (genericPoint X) = genericPoint S := j.injective (hη.trans hj.symm)
  let : Algebra Y.functionField S.functionField := (genericFieldMap j hj).hom.toAlgebra
  let : Algebra S.functionField X.functionField := (genericFieldMap f hf).hom.toAlgebra
  let : Algebra Y.functionField X.functionField :=
    (genericFieldMap (f ≫ j) hη).hom.toAlgebra
  let : IsScalarTower Y.functionField S.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom
        (OAI.AlgebraicGeometry.Divisors.LineBundles.GenericFieldComposition.BundleCycles.genericFieldMap_comp f j hf hj))
  let : IsIso (genericFieldMap j hj) := by
    unfold genericFieldMap
    infer_instance
  let : Module.Finite Y.functionField S.functionField :=
    Module.Finite.of_surjective (Algebra.linearMap Y.functionField S.functionField)
      (asIso (genericFieldMap j hj)).commRingCatIsoToRingEquiv.surjective
  let : Module.Finite S.functionField X.functionField :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.FunctionFields.BundleCycles.finiteMorphism_functionField_finite f hf
  exact Module.Finite.trans S.functionField X.functionField

theorem finiteEtaleOpen_functionField_finite {X S Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ S) [Etale f] [IsFinite f]
    (j : S ⟶ Y) [IsOpenImmersion j] :
    letI := (genericFieldMap (f ≫ j) (finiteEtaleOpen_genericPoint f j)).hom.toAlgebra
    Module.Finite Y.functionField X.functionField := by
  let : Nonempty S := ⟨f (genericPoint X)⟩
  let : IsIntegral S := isIntegral_of_isOpenImmersion j
  exact finiteOpen_functionField_finite f j (finiteEtaleOpen_genericPoint f j)

#print axioms finiteEtaleOpen_functionField_finite

end

end MumfordUpstream.FiniteCoverCompactification
