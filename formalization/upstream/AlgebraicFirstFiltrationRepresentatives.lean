import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
import OAI.AlgebraicGeometry.Comparison.Betti.Brutal
import OAI.AlgebraicGeometry.Comparison.Betti.BrutalComplexMap
import OAI.AlgebraicGeometry.ComplexMultiplication.DerivedShiftedLowestDegree
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleForget
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! Closed degree-one representatives for the original algebraic filtration. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration
open OAI.AlgebraicGeometry.ComplexMultiplication.DerivedShiftedLowestDegree
open scoped AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase)

private abbrev C := Algebraic.Sheaves.ComplexSheaves X
private abbrev A := Algebraic.Sheaves.constantComplexSheaf X
private abbrev K := algebraicTruncationComplexInt X 1

theorem firstTruncation_isStrictlyGE : (K X).IsStrictlyGE 1 := by
  constructor
  intro i hi
  let e := ComplexShape.embeddingUpIntGE 0
  let L := brutal (Algebraic.Sheaves.algebraicDeRhamSheafComplex X) 1
  change IsZero ((L.extend e).X i)
  by_cases hz : i = 0
  · subst i
    exact (Brutal.Complex.brutal_isZero_X_below _ 1 0 (by decide)).of_iso
      (L.extendXIso e (i := 0) (i' := 0) rfl)
  · apply L.isZero_extend_X e
    intro j hj
    have hj' : (j : ℤ) = i := by simpa [e] using hj
    have hk : 1 + ((j - 1 : ℕ) : ℤ) = i := by omega
    exact hi (j - 1) (by simpa using hk)

/-- Degree one of the original algebraic truncation is the native
algebraic one-form sheaf before truncation. -/
def firstTruncationFormIso :
    (K X).X 1 ≅ (Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X 1 := by
  let L := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
  exact ((brutal L 1).extendXIso (ComplexShape.embeddingUpIntGE 0) (i := 1) (i' := 1) rfl) ≪≫
    BrutalComplexMap.Hodge.brutalRetainedTermIso L 1 1 (by decide)

/-- Evaluate a closed representative on the unit of the constant
sheaf and read it in the actual structure-module one-form sheaf. -/
def exteriorSectionOfFirstTruncation (u : A X ⟶ (K X).X 1) :
    Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1, ⊤) := by
  let L := (Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X 1
  let D := ModuleCat.of ℂ ℂ
  let adj := constantSheafAdj (Opens.grothendieckTopology X.left) (ModuleCat.{0} ℂ) isTerminalTop
  let t := (adj.homEquiv D L (u ≫ (firstTruncationFormIso X).hom)) (1 : ℂ)
  exact (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1).inv.hom.app (op ⊤) t

/-- Every actual truncated algebraic de Rham class in degree one has a
closed representative from the constant sheaf to the retained degree-one term. -/
def firstTruncationClosedMap (u : A X ⟶ (K X).X 1) (hu : u ≫ (K X).d 1 2 = 0) :
    ShiftedHom ((CochainComplex.singleFunctor (C X) 0).obj (A X)) (K X) (1 : ℤ) :=
  Cocycle.equivHomShift.symm (Cocycle.fromSingleMk u
    (by decide : (0 : ℤ) + 1 = 1) 2 (by decide) hu)

theorem algebraicTruncatedH1_has_closedRepresentative (a : algebraicTruncatedCohomology X 1 1) :
    ∃ (u : A X ⟶ (K X).X 1) (hu : u ≫ (K X).d 1 2 = 0),
      (firstTruncationClosedMap X u hu).map DerivedCategory.Q = a := by
  let : (K X).IsStrictlyGE 1 := firstTruncation_isStrictlyGE X
  obtain ⟨g,hg⟩ := shiftedDerivedMap_surjective_from_single (A X) (K X) (1 : ℤ) a
  obtain ⟨u,hu,h⟩ := Cocycle.fromSingleMk_surjective (Cocycle.equivHomShift g)
    1 (by decide) 2 (by decide)
  refine ⟨u,hu,?_⟩
  unfold firstTruncationClosedMap
  rw [h, AddEquiv.symm_apply_apply]
  exact hg

/-- The algebraic filtration in degree one is supplied by closed global
one-form representatives on the original scheme. -/
theorem algebraicFilteredH1_has_closedRepresentative
    (a : Algebraic.Sheaves.algebraicDeRham X 1)
    (ha : a ∈ OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66 X 1 1) :
    ∃ (u : A X ⟶ (K X).X 1) (hu : u ≫ (K X).d 1 2 = 0),
      algebraicTruncationClass X 1 1 ((firstTruncationClosedMap X u hu).map DerivedCategory.Q) = a := by
  obtain ⟨v,hv⟩ := (filtration66_mem_iff_truncatedClass X 1 1 a).mp ha
  obtain ⟨u,hu,h⟩ := algebraicTruncatedH1_has_closedRepresentative X v
  exact ⟨u,hu,(congrArg (algebraicTruncationClass X 1 1) h).trans hv⟩

#print axioms algebraicTruncatedH1_has_closedRepresentative
#print axioms algebraicFilteredH1_has_closedRepresentative

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
