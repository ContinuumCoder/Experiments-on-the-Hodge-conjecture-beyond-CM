import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.AlgebraicFirstFiltrationLinear
import OAI.AlgebraicGeometry.Comparison.Betti.StandardSmoothExteriorRank
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Algebraic one-forms on the actual smooth compact curves are closed. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.AffineDimension.Realization

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false

variable (X : Over ProjectiveSpace.complexBase) [IsIntegral X.left] [Smooth X.hom]
variable (hdim : functionFieldDifferentialDimension X.hom = 1)

local notation "T" => algebraicTruncationComplexInt X 1
local notation "M" => Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 2

include hdim

private theorem chartTwoForms_subsingleton (x : (X).left) :
    Subsingleton Γ(M, standardSmoothChart X x) := by
  let U := standardSmoothChart X x
  let : Nonempty U := ⟨⟨x,(standardSmoothChart_spec X x).1⟩⟩
  let I := exteriorFrameIndex (Open.AffineIsoEvaluation.openOver X U) 2
  have hd := StandardSmoothExteriorRank.standardSmooth_openExteriorFrameIndex_card X U 2
  rw [hdim] at hd
  have h0 : Nat.card I = 0 := hd.trans (by decide)
  let : IsEmpty I := ⟨fun i => by
    let : Nonempty I := ⟨i⟩
    exact (Nat.ne_of_gt (Nat.card_pos (α := I))) h0⟩
  let R := (X).left.ringCatSheaf.over U
  let F := SheafOfModules.free (R := R) I
  let iso := smoothExteriorChartFrameIso X x 2
  have hF : IsZero F := (IsZero.iff_id_eq_zero _).mpr (F.freeHomEquiv.injective (funext isEmptyElim))
  have hM : IsZero ((M).over U) := hF.of_iso iso.symm
  let V := op (Over.mk (𝟙 U))
  have hi := congrArg (fun f => f.val.app V) ((IsZero.iff_id_eq_zero _).mp hM)
  have hi' : (𝟙 ((M).val.obj (op U))) = 0 := hi
  constructor
  intro s t
  have hs : s = 0 := ConcreteCategory.congr_hom hi' s
  have ht : t = 0 := ConcreteCategory.congr_hom hi' t
  exact hs.trans ht.symm

/-- The original exterior sheaf in degree two has only the zero global
section on either smooth projective normalization. -/
theorem smoothCurveAlgebraicTwoForms_subsingleton : Subsingleton Γ(M, ⊤) := by
  let N : TopCat.Sheaf AddCommGrpCat (TopCat.of (X).left) :=
    (SheafOfModules.toSheaf (X).left.ringCatSheaf).obj M
  have hc : (⊤ : (X).left.Opens) ≤ ⨆ x : (X).left, standardSmoothChart X x := by
    intro x _
    exact (le_iSup (standardSmoothChart X) x) (standardSmoothChart_spec X x).1
  constructor
  intro s t
  apply N.eq_of_locally_eq' (standardSmoothChart X) ⊤ (fun _ => homOfLE le_top) hc
  intro x
  exact (chartTwoForms_subsingleton X hdim x).allEq _ _

/-- Every actual algebraic one-form gives a closed representative of the
first filtration of the original de Rham complex. -/
theorem smoothCurveFirstTruncation_closed (u : Algebraic.Sheaves.constantComplexSheaf X ⟶ (T).X 1) :
    u ≫ (T).d 1 2 = 0 := by
  let k := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
  let e := ((brutal k 1).extendXIso (ComplexShape.embeddingUpIntGE 0) (i := 2) (i' := 2) rfl) ≪≫
    BrutalComplexMap.Hodge.brutalRetainedTermIso k 1 2 (by decide)
  let h := ConstantSheafSections.constantHomSectionsLinearEquiv ((T).X 2)
  let es := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 2).inv.hom.app (op ⊤)
  have he : Function.Injective (fun y : ((T).X 2).obj.obj (op ⊤) => e.hom.hom.app (op ⊤) y) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op ⊤))).injective
  have hi : Function.Injective es := (ConcreteCategory.bijective_of_isIso es).injective
  apply h.injective
  apply he
  apply hi
  exact (smoothCurveAlgebraicTwoForms_subsingleton X hdim).allEq _ _

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => compactPeriodOver b p hp

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := (compactPeriodSmoothProjectivePresentation b p hp).smooth

theorem periodAlgebraicTwoForms_subsingleton :
    Subsingleton Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 2, ⊤) :=
  smoothCurveAlgebraicTwoForms_subsingleton X (compactPeriod_functionFieldDifferentialDimension b p hp)

theorem periodFirstTruncation_closed
    (u : Algebraic.Sheaves.constantComplexSheaf X ⟶ (algebraicTruncationComplexInt X 1).X 1) :
    u ≫ (algebraicTruncationComplexInt X 1).d 1 2 = 0 :=
  smoothCurveFirstTruncation_closed X (compactPeriod_functionFieldDifferentialDimension b p hp) u

#print axioms periodAlgebraicTwoForms_subsingleton
#print axioms periodFirstTruncation_closed

end

end MumfordUpstream.CyclicPeriodCompactCurve
