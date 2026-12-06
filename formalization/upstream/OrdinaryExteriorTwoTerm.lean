import MumfordUpstream.OrdinaryExteriorDifferentialSections
import Mumford.TwoTermRealization
import MumfordUpstream.TwoTermPreviousRealization

/-! The two ordinary exterior degrees enter the original de Rham
complex with their original differential and top coefficient. -/

namespace MumfordUpstream.OrdinaryExteriorTwoTerm

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open AlgebraicGeometry MumfordUpstream.AlgebraicExteriorModuleSheaf Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev U (X : Over complexBase) := sheafCompose (Opens.grothendieckTopology X.left) (forget₂ C A)
private abbrev S (X : Over complexBase) := TopCat.Sheaf A X.left

local instance ordinaryExteriorForgetZero (X : Over complexBase) : (U X).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev K (X : Over complexBase) :=
  ((U X).mapHomologicalComplex (.up ℕ)).obj (Algebraic.Sheaves.algebraicDeRhamSheafComplex X)
private abbrev L (X : Over complexBase) (n : ℕ) := (SheafOfModules.toSheaf X.left.ringCatSheaf).obj (exteriorModuleSheaf X n)

private abbrev XAt {X : Over complexBase} (Q : CochainComplex (S X) ℕ) (n : ℕ) :=
  Q.extendXIso E (show E.f n = (n : ℤ) by simp [E])

variable (X : Over complexBase) (Q : CochainComplex (S X) ℕ) (m : K X ⟶ Q)

def ordinaryExteriorMappedTerm (n : ℕ) :
    L X n ⟶ (Q.extend E).X (n : ℤ) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X n).hom ≫ m.f n ≫ (XAt Q n).inv

private theorem ordinaryExteriorMappedTerm_comm :
    ordinaryExteriorMappedTerm X Q m 4 ≫ (Q.extend E).d 4 5 =
    ordinaryExteriorDifferential X 4 ≫ ordinaryExteriorMappedTerm X Q m 5 := by
  let a := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 4)
  let b := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 5)
  have hd : (Q.extend E).d 4 5 = (XAt Q 4).hom ≫ Q.d 4 5 ≫ (XAt Q 5).inv :=
    Q.extend_d_eq E (i := (4 : ℕ)) (j := (5 : ℕ)) (by decide) (by decide)
  have hm : m.f 4 ≫ Q.d 4 5 = (K X).d 4 5 ≫ m.f 5 := m.comm 4 5
  rw [hd]
  change (a.hom ≫ m.f 4 ≫ (XAt Q 4).inv) ≫ (XAt Q 4).hom ≫ Q.d 4 5 ≫ (XAt Q 5).inv =
    (a.hom ≫ (K X).d 4 5 ≫ b.inv) ≫ b.hom ≫ m.f 5 ≫ (XAt Q 5).inv
  simp only [Category.assoc,Iso.inv_hom_id_assoc,reassoc_of% hm]

def ordinaryExteriorTwoTermMap (h₆ : IsZero (Q.X 6)) :
    (twoTerm (ordinaryExteriorDifferential X 4) 5).obj ⟶ Q.extend E :=
  toCochainComplex (ordinaryExteriorDifferential X 4) 5 (Q.extend E)
    (ordinaryExteriorMappedTerm X Q m 4) (ordinaryExteriorMappedTerm X Q m 5)
    (ordinaryExteriorMappedTerm_comm X Q m) ((h₆.of_iso (XAt Q 6)).eq_zero_of_tgt _)

theorem ordinaryExteriorTwoTermMap_lastTerm_f (h₆ : IsZero (Q.X 6)) :
    ((lastTermInclusion (ordinaryExteriorDifferential X 4) 5).hom ≫ ordinaryExteriorTwoTermMap X Q m h₆).f 5 =
    (singleObjXSelf (.up ℤ) 5 (L X 5)).hom ≫ ordinaryExteriorMappedTerm X Q m 5 :=
  lastTermInclusion_toCochainComplex_f .. 

theorem ordinaryExteriorTwoTermMap_previous_f (h₆ : IsZero (Q.X 6)) :
    (ordinaryExteriorTwoTermMap X Q m h₆).f 4 =
      (MumfordUpstream.TwoTermResidueSequence.twoTermPreviousTermIso (ordinaryExteriorDifferential X 4) 5).hom ≫
        ordinaryExteriorMappedTerm X Q m 4 :=
  MumfordUpstream.TwoTermResidueSequence.twoTermPreviousRealization_f ..

#print axioms ordinaryExteriorTwoTermMap_lastTerm_f
#print axioms ordinaryExteriorTwoTermMap_previous_f

end
end MumfordUpstream.OrdinaryExteriorTwoTerm
