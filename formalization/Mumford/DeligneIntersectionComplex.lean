import Mathlib

/-!
# The rational Deligne complex for isolated singularities

For the inclusion `j` of the smooth open of a complex `d`-fold with isolated
singularities, the unshifted middle-perversity Deligne complex is
`τ≤(d - 1) Rj_* ℚ`. This uses the ordinary standard truncation in the
bounded-below derived category of sheaves of rational vector spaces.
-/

namespace Mumford.DeligneIntersectionComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

abbrev RationalSheaves (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℚ)

-- As in OpenAI's module sheafification argument, the filtered colimits
-- needed by the two-plus construction fit in the coefficient universe.
local instance rationalHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalHasDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev rationalPushforward {U X : TopCat.{0}} (j : U ⟶ X) :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) j

local instance rationalPushforwardAdditive {U X : TopCat.{0}} (j : U ⟶ X) :
    (rationalPushforward j).Additive where
  map_add := by
    intro A B f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

def constantRationalSheaf (X : TopCat.{0}) : RationalSheaves X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

def constantRationalComplex (X : TopCat.{0}) : DerivedCategory.Plus (RationalSheaves X) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)

/-- The unshifted rational intersection complex for the single isolated
singularity step of Deligne's construction. -/
def deligneComplex {U X : TopCat.{0}} (j : U ⟶ X) (_ : Topology.IsOpenEmbedding j) (d : ℕ) :
    DerivedCategory.Plus (RationalSheaves X) :=
  (DerivedCategory.Plus.TStructure.t.truncLE ((d : ℤ) - 1)).obj
    ((rationalPushforward j).rightDerivedFunctorPlus.obj (constantRationalComplex U))

theorem deligneComplex_isLE {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) :
    (deligneComplex j hj d).IsLE ((d : ℤ) - 1) := by
  unfold deligneComplex
  infer_instance

def rightDerivedPushforwardIdIso (X : TopCat.{0}) :
    (rationalPushforward (𝟙 X)).rightDerivedFunctorPlus ≅ 𝟭 _ := by
  let C := RationalSheaves X
  let F : C ⥤ C := rationalPushforward (𝟙 X)
  let Q := DerivedCategory.Plus.Q (C := C)
  let e : Q ⋙ 𝟭 _ ≅ F.mapCochainComplexPlus ⋙ Q := Iso.refl _
  let W := CochainComplex.Plus.quasiIso C
  have := Functor.isRightDerivedFunctor_of_inverts W (𝟭 _) e
  exact Functor.rightDerivedUnique F.rightDerivedFunctorPlus (𝟭 _) F.rightDerivedFunctorPlusUnit e.inv W

@[reassoc]
theorem rightDerivedPushforwardIdIso_normalized (X : TopCat.{0}) (K : CochainComplex.Plus (RationalSheaves X)) :
    (rationalPushforward (𝟙 X)).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedPushforwardIdIso X).hom.app (DerivedCategory.Plus.Q.obj K) =
    𝟙 (DerivedCategory.Plus.Q.obj K) := by
  let C := RationalSheaves X
  let F : C ⥤ C := rationalPushforward (𝟙 X)
  let Q := DerivedCategory.Plus.Q (C := C)
  let e : Q ⋙ 𝟭 _ ≅ F.mapCochainComplexPlus ⋙ Q := Iso.refl _
  let W := CochainComplex.Plus.quasiIso C
  have := Functor.isRightDerivedFunctor_of_inverts W (𝟭 _) e
  exact (Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus (𝟭 _)
    F.rightDerivedFunctorPlusUnit e.inv W (𝟙 _) K).trans (Category.id_comp _)

/-- On a smooth space of positive dimension the identity inclusion gives the
constant rational sheaf in degree zero. -/
def deligneComplex_id (X : TopCat.{0}) (d : ℕ) (hd : 0 < d) :
    deligneComplex (𝟙 X) Topology.IsOpenEmbedding.id d ≅ constantRationalComplex X := by
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let K := constantRationalComplex X
  letI : K.IsLE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj
    (constantRationalSheaf X)).IsLE 0)
  letI : K.IsLE ((d : ℤ) - 1) := t.isLE_of_le K 0 _ (by omega)
  exact (t.truncLE ((d : ℤ) - 1)).mapIso ((rightDerivedPushforwardIdIso X).app K) ≪≫
    asIso ((t.truncLEι ((d : ℤ) - 1)).app K)

/-- Global sections on the topological site, the right adjoint of the constant sheaf functor. -/
def rationalGlobalSections (X : TopCat.{0}) : RationalSheaves X ⥤ ModuleCat.{0} ℚ :=
  Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

local instance rationalGlobalSectionsRightAdjoint (X : TopCat.{0}) :
    (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).isRightAdjoint

local instance rationalGlobalSectionsAdditive (X : TopCat.{0}) :
    (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- These are the sections over the whole space. -/
def rationalGlobalSections_topIso (X : TopCat.{0}) :
    rationalGlobalSections X ≅
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).obj (Opposite.op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens X))

def rationalGlobalSections_pushforwardIso {U X : TopCat.{0}} (j : U ⟶ X) :
    rationalPushforward j ⋙ rationalGlobalSections X ≅ rationalGlobalSections U :=
  Functor.isoWhiskerLeft _ (rationalGlobalSections_topIso X) ≪≫
    Iso.refl _ ≪≫ (rationalGlobalSections_topIso U).symm

local instance rationalModuleDerivedCategory : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

/-- Derived global sections on the actual bounded-below derived category of rational sheaves. -/
def derivedRationalGlobalSections (X : TopCat.{0}) :
    DerivedCategory.Plus (RationalSheaves X) ⥤ DerivedCategory.Plus (ModuleCat.{0} ℚ) :=
  (rationalGlobalSections X).rightDerivedFunctorPlus

/-- Degree-`n` hypercohomology, as a functor on the bounded-below derived category. -/
def rationalHypercohomology (X : TopCat.{0}) (n : ℤ) :
    DerivedCategory.Plus (RationalSheaves X) ⥤ ModuleCat.{0} ℚ :=
  derivedRationalGlobalSections X ⋙ DerivedCategory.Plus.homologyFunctor _ n

def rationalSheafCohomology (X : TopCat.{0}) (n : ℤ) (F : RationalSheaves X) : ModuleCat.{0} ℚ :=
  (rationalHypercohomology X n).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)

/-- Unshifted rational intersection cohomology for the indicated isolated-singularity step. -/
def rationalIntersectionCohomology {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (d : ℕ) (n : ℤ) : ModuleCat.{0} ℚ :=
  (rationalHypercohomology X n).obj (deligneComplex j hj d)

/-- On a smooth space, intersection cohomology agrees with ordinary derived
global-section cohomology of the constant rational sheaf. -/
def rationalIntersectionCohomology_id (X : TopCat.{0}) (d : ℕ) (hd : 0 < d) (n : ℤ) :
    rationalIntersectionCohomology (𝟙 X) Topology.IsOpenEmbedding.id d n ≅
      rationalSheafCohomology X n (constantRationalSheaf X) :=
  (rationalHypercohomology X n).mapIso (deligneComplex_id X d hd)

end

end Mumford.DeligneIntersectionComplex
