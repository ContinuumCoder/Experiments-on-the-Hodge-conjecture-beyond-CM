import MumfordUpstream.CurveFiniteSurfaceCoverSum

/-! Compact surface corrections need parabolicity of the quotient
coefficient alone. -/

namespace MumfordUpstream.CurveFiniteSurfaceLeray

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.DerivedOpenSupport
open Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality Mumford.CurveSheafLifting Mumford.FiniteDirectImage
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev opTop {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)

variable {X B : TopCat.{0}} {V : Opens B} (f : X ⟶ B)

private abbrev f₀ := restrictedMap f V
private abbrev K := directImageConstant (f₀ f (V := V))

private abbrev surfaceCoefficient (C : CompactSurfaceCover V)
    (u : (directImageConstant C.ν)⟦(-4 : ℤ)⟧ ⟶ K f (V := V)) :=
  finiteCoverSurfaceCoefficient C.ν (finiteCover_isClosedMap C.covering C.finiteFibres) C.finiteFibres u

/-- An actual lower-Leray term with parabolic quotient admits compact
surface corrections that remove its quotient and retain its lower step. -/
theorem exists_finiteSurfaceCorrection_of_parabolic_quotient
    {I : Type} [Fintype I] (C : I → CompactSurfaceCover V)
    (u : ∀ i, (directImageConstant (C i).ν)⟦(-4 : ℤ)⟧ ⟶ K f (V := V))
    {L : RationalSheaves (opTop V)} (a : (h (opTop V) 4).obj (K f (V := V)) ⟶ L)
    (s : ∀ i, L ⟶ (C i).coefficient)
    (hs : ∑ i, s i ≫ surfaceCoefficient f (C i) (u i) ≫ a = 𝟙 L)
    (y : (H (opTop V) 5).obj (((t (opTop V)).truncLE 4).obj (K f (V := V))))
    (hy : sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) y) ∈
      parabolicImage V.inclusion' L) :
    ∃ (z : ∀ i, (C i).cohomology)
      (w : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K f (V := V)))),
      lerayStepOne (f₀ f (V := V)) 5 w = lerayStepOne (f₀ f (V := V)) 5 y -
          ∑ i, compactSurfaceCoverAction f (C i) (u i) (z i) ∧
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) w) = 0 := by
  classical
  let step := (firstStepToDegreeOne (opTop V) 4).app (K f (V := V))
  let b (i : I) : (C i).coefficient ⟶ L := surfaceCoefficient f (C i) (u i) ≫ a
  obtain ⟨z,hz⟩ := exists_finite_compactSurfaceCover_lift C b s hs _ hy
  have hOne (i : I) := exists_finiteCover_firstLeray (C i).ν
    (finiteCover_isClosedMap (C i).covering (C i).finiteFibres) (C i).finiteFibres (u i)
    ((C i).compactRestriction (z i))
  choose w hw hwC using hOne
  let c := hypercohomology_pushforwardIso (f₀ f (V := V)) 5
    (constantRationalComplex (opTop ((Opens.map f).obj V)))
  have hAct (i : I) : lerayStepOne (f₀ f (V := V)) 5 (w i) =
      compactSurfaceCoverAction f (C i) (u i) (z i) := by
    have hf := compactCoverClass_as_native_restriction V (C i).i (C i).ν (C i).νbar
      (C i).comm (C i).openEmbedding (C i).covering (C i).finiteFibres
      (C i).closedMap (C i).finiteCompactFibres (z i)
    change (H (opTop V) 1).map _ ((C i).compactRestriction (z i)) = _ at hf
    exact congrArg c.hom ((hw i).trans (congrArg (shiftedCohomologyMap 4 1 (u i)) hf))
  have hC (i : I) : sheafCohomologyMap a 1 (step (w i)) =
      sheafCohomologyMap (b i) 1 ((C i).compactRestriction (z i)) := by
    change sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) (w i)) = _
    rw [hwC i]
    let G := DerivedCategory.Plus.singleFunctor (RationalSheaves (opTop V)) 0 ⋙ H (opTop V) 1
    exact (ConcreteCategory.congr_hom (G.map_comp (surfaceCoefficient f (C i) (u i)) a) _).symm
  let y₀ : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K f (V := V))) := y
  refine ⟨z,y₀ - ∑ i, w i,?_,?_⟩
  · change (lerayStepOne (f₀ f (V := V)) 5).hom (y₀ - ∑ i, w i) = _
    rw [map_sub, map_sum]
    exact congrArg ((lerayStepOne (f₀ f (V := V)) 5 y) - ·) (Finset.sum_congr rfl (fun i _ => hAct i))
  · change (sheafCohomologyMap a 1).hom (step.hom (y₀ - ∑ i, w i)) = 0
    rw [map_sub, map_sum, map_sub, map_sum]
    change sheafCohomologyMap a 1 (step y) - ∑ i, sheafCohomologyMap a 1 (step (w i)) = 0
    rw [show (∑ i, sheafCohomologyMap a 1 (step (w i))) = _ from
      Finset.sum_congr rfl (fun i _ => hC i), hz, sub_self]

#print axioms exists_finiteSurfaceCorrection_of_parabolic_quotient

end

end MumfordUpstream.CurveFiniteSurfaceLeray
