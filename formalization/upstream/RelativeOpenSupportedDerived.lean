import MumfordUpstream.RelativeOpenSupportedSections
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.Functor

/-! The supported de Rham cone and the actual supported singular sheaf
have naturally isomorphic derived models on a Euclidean chart. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev C := ModuleCat.{0} ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Sh (X : TopCat.{0}) := X.Sheaf C
private abbrev PresheafComplex (X : TopCat.{0}) := X.Presheaf (CochainComplex C ℤ)

local instance complexHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance hasDerivedSheaves (X : TopCat.{0}) : HasDerivedCategory (Sh X) :=
  HasDerivedCategory.standard _

private def presheafComplex {X : TopCat.{0}} (P : PresheafComplex X) :
    CochainComplex (X.Presheaf C) ℤ where
  X n := P ⋙ HomologicalComplex.eval C (.up ℤ) n
  d i j :=
    { app := fun U => (P.obj U).d i j
      naturality := fun _ _ f => (P.map f).comm i j }
  shape i j h := NatTrans.ext (funext fun U => (P.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (P.obj U).d_comp_d i j k)

private def presheafComplexMap {X : TopCat.{0}} {P Q : PresheafComplex X} (f : P ⟶ Q) :
    presheafComplex P ⟶ presheafComplex Q where
  f n := Functor.whiskerRight f (HomologicalComplex.eval C (.up ℤ) n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private abbrev sheafifyComplex (X : TopCat.{0}) :=
  (presheafToSheaf (J X) C).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Form the complex of sheaves attached to a natural family of
open-set cochain complexes. -/
def sheafModel {X : TopCat.{0}} (P : PresheafComplex X) :
    CochainComplex (Sh X) ℤ := (sheafifyComplex X).obj (presheafComplex P)

private theorem presheafComplexMap_quasiIso {X : TopCat.{0}}
    {P Q : PresheafComplex X} (f : P ⟶ Q) (h : ∀ U, QuasiIso (f.app U)) :
    QuasiIso (presheafComplexMap f) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).2
  intro U
  exact h U

/-- Sectionwise cohomology equivalences give isomorphic derived
models after genuine sheafification. -/
def sheafModelDerivedIso {X : TopCat.{0}} {P Q : PresheafComplex X} (f : P ⟶ Q)
    (hf : ∀ U, QuasiIso (f.app U)) :
    DerivedCategory.Q.obj (sheafModel P) ≅ DerivedCategory.Q.obj (sheafModel Q) := by
  let : QuasiIso (presheafComplexMap f) := presheafComplexMap_quasiIso f hf
  let f' : sheafModel P ⟶ sheafModel Q := (sheafifyComplex X).map (presheafComplexMap f)
  let : QuasiIso f' := inferInstanceAs (QuasiIso ((sheafifyComplex X).map (presheafComplexMap f)))
  let : IsIso (DerivedCategory.Q.map f') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Sh X) f').mpr inferInstance
  exact asIso (DerivedCategory.Q.map f')

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance euclideanHasDerivedSheaves : HasDerivedCategory (Sh (TopCat.of E)) :=
  hasDerivedSheaves (TopCat.of E)

/-- On a finite-dimensional Euclidean chart, the actual de Rham
support cone maps to the derived model of the actual supported singular
sheaf, with support in the closed complement of the chosen open. -/
def supportedDerivedDeRhamBettiIso (O : Opens E) :
    DerivedCategory.Q.obj
      (sheafModel (openPairConePresheaf (X := TopCat.of E)
        (OpenDeRham.openManifoldDeRhamPresheaf E E) O)) ≅
    DerivedCategory.Q.obj (sheafModel (supportedShiftedPresheaf O)) :=
  sheafModelDerivedIso (integratePresheaf O) (fun U => integrate_quasiIso (unop U) O) ≪≫
    (sheafModelDerivedIso (restrictToSmoothPresheaf O) (fun U => restrictToSmooth_quasiIso (unop U) O)).symm ≪≫
    (sheafModelDerivedIso (relativeToSingularCone O) (fun U => relativeToSingularCone_quasiIso (unop U) O)).symm ≪≫
    sheafModelDerivedIso (relativeToSupportedSections O) (fun U => relativeToSupportedSections_quasiIso (unop U) O)

#print axioms supportedDerivedDeRhamBettiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
