import OAI.AlgebraicTopology.Support.FlasqueComparison
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! # The derived support functor on bounded-below flasque complexes -/

namespace MumfordUpstream.FlasqueSupportNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

/-- A bounded-below complex of flasque sheaves computes its own derived sections with support. -/
theorem supportedUnit_isIso_of_flasque (X : TopCat.{0}) (U : Opens X) (K : CochainComplex.Plus (ASh X))
    (a : ℤ) [K.obj.IsStrictlyGE a] (hK : ∀ n, (K.obj.X n).IsFlasque) :
    IsIso ((sheafSectionsSupportedOutside X U).rightDerivedFunctorPlusUnit.app K) := by
  let F := sheafSectionsSupportedOutside X U
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let : L.obj.IsStrictlyGE a := hL
  let ι := (InjectiveObject.ι (ASh X)).mapCochainComplexPlus
  let K' := ι.obj L
  let : K'.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (ASh X)).mapHomologicalComplex (.up ℤ)).obj L.obj) a
    infer_instance
  let : QuasiIso i.hom := hi
  have hL' (n : ℤ) : (K'.obj.X n).IsFlasque := by
    let : Injective (K'.obj.X n) := (L.obj.X n).property
    exact InjectiveFlasque.TopCat.injective_isFlasque X _
  have hmap : QuasiIso (F.mapCochainComplexPlus.map i).hom :=
    FlasqueComparison.TopCat.Sheaf.sheafSectionsSupportedOutside_map_quasiIso_of_flasque X U i.hom a a hK hL'
  let q := DerivedCategory.Plus.Q (C := ASh X)
  let : IsIso (q.map i) := Localization.inverts q (CochainComplex.Plus.quasiIso _) i hi
  let : IsIso (q.map (F.mapCochainComplexPlus.map i)) := Localization.inverts q
    (CochainComplex.Plus.quasiIso _) (F.mapCochainComplexPlus.map i) hmap
  let : IsIso (F.rightDerivedFunctorPlusUnit.app K') := inferInstance
  have e := F.rightDerivedFunctorPlusUnit.naturality i
  change q.map (F.mapCochainComplexPlus.map i) ≫ F.rightDerivedFunctorPlusUnit.app K' =
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (q.map i) at e
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (q.map i)) := by
    rw [← e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (q.map i))

/-- Equality after localization remains equality on the genuine supported models
when computed on a bounded-below flasque target. -/
theorem localized_supportMap_eq (X : TopCat.{0}) (U : Opens X)
    {K L : CochainComplex.Plus (ASh X)} {f g : K ⟶ L}
    (a : ℤ) [L.obj.IsStrictlyGE a] (hL : ∀ n, (L.obj.X n).IsFlasque)
    (h : (DerivedCategory.Plus.Q (C := ASh X)).map f = DerivedCategory.Plus.Q.map g) :
    (DerivedCategory.Plus.Q (C := ASh X)).map ((sheafSectionsSupportedOutside X U).mapCochainComplexPlus.map f) =
      DerivedCategory.Plus.Q.map ((sheafSectionsSupportedOutside X U).mapCochainComplexPlus.map g) := by
  let F := sheafSectionsSupportedOutside X U
  let q := DerivedCategory.Plus.Q (C := ASh X)
  let u := F.rightDerivedFunctorPlusUnit.app L
  letI : IsIso u := supportedUnit_isIso_of_flasque X U L a hL
  apply (cancel_mono u).1
  have hf := F.rightDerivedFunctorPlusUnit.naturality f
  have hg := F.rightDerivedFunctorPlusUnit.naturality g
  exact hf.trans ((congrArg (fun a => F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map a) h).trans hg.symm)

#print axioms supportedUnit_isIso_of_flasque
#print axioms localized_supportMap_eq

end

end MumfordUpstream.FlasqueSupportNormalization
