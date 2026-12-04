import MumfordUpstream.LerayFiberRestrictionGlobalNormalization
import MumfordUpstream.FiberLocalSystem

/-! On a connected smooth parameter open a single actual fibre
detects the native Leray edge. -/

namespace MumfordUpstream.CurveSmoothLerayEdge

open CategoryTheory Limits TopologicalSpace Opposite Triangulated TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.LerayFiberRestriction Mumford.CurveFiberStalk Mumford.FiberLocalSystem
open Mumford.FiberBettiStalk Mumford.CurveDerivedLocalEdge Mumford.SimplyConnectedLocalSheaf
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)

private theorem truncUpper_homology_isIso {S : TopCat.{0}} (q : ℤ) (K : D S) :
    IsIso ((H S q).map (((t S).truncGEπ q).app K)) := by
  let T := ((t S).triangleLTGE q).obj K
  have hT := (t S).triangleLTGE_distinguished q K
  have ht₀ : T.obj₁.IsLE (q - 1) := by dsimp [T]; infer_instance
  have ht₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE (q - 2) :=
    (t S).isLE_shift T.obj₁ (q - 1) 1 (q - 2) (by omega)
  exact homology_second_isIso_of_vanish (H S q) T hT
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (q - 1) q (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (q - 2) q (by omega))

private theorem evalGerm_injective_of_iso {S : TopCat.{0}} (s : S) {A B : RationalSheaves S}
    (e : A ≅ B) (h : Function.Injective (evalGerm s A).hom) :
    Function.Injective (evalGerm s B).hom := by
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op ⊤))).1
  apply h
  have he : evalGerm s B ≫ (stalkFunctor R s).map e.inv.hom =
      e.inv.hom.app (op ⊤) ≫ evalGerm s A :=
    stalkFunctor_map_germ ⊤ s (by trivial) e.inv.hom
  exact (ConcreteCategory.congr_hom he x).symm.trans
    ((congrArg ((stalkFunctor R s).map e.inv.hom).hom hxy).trans (ConcreteCategory.congr_hom he y))

/-- The actual smooth fibre tests the canonical degree-five edge,
with the ordinary singular pullback rather than an abstract fibre map. -/
theorem lerayEdge_zero_of_fibre_zero {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [PreconnectedSpace S]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S)
    (hchart : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧
      IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy))
    (x : Basic.singularCohomology Q X n)
    (hx : Functor.singularCohomologyPullback Q (fiberInclusion f s) n x = 0) :
    lerayEdge f (n : ℤ) ((totalBettiSheafIso f I n).hom x) = 0 := by
  let K := directImageConstant f
  let H₀ := H S (n : ℤ)
  let u := ((t S).truncGEπ (n : ℤ)).app K
  let p := H₀.map u
  let : IsIso p := truncUpper_homology_isIso (n : ℤ) K
  have hEval : Function.Injective (evalGerm s (H₀.obj K)).hom :=
    globalGerm_injective _ (directImage_hasLocalGermCharts f I n hchart) s
  have hTruncEval := evalGerm_injective_of_iso s (asIso p) hEval
  have hbasis (V : Opens S) (hs : s ∈ V) :
      ∃ U : Opens S, ∃ h : s ∈ U, U ≤ V ∧ Nonempty (ProductChart f s U h) := by
    obtain ⟨U,hU,hLe,_,h⟩ := hchart s V hs
    exact ⟨U,hU,hLe,h s hU⟩
  have hRange := firstStepToBetti_range_eq_fiberKernel f I n s hbasis hTruncEval
  obtain ⟨y,hy⟩ := (show x ∈ (firstStepToBetti f I n s).hom.range from
    hRange ▸ LinearMap.mem_ker.mpr hx)
  rw [← hy]
  have hCanon := ConcreteCategory.congr_hom (firstStepToBetti_eq_canonical f I n s) y
  let c := (totalBettiSheafIso f I n)
  have hNorm : c.hom (firstStepToBetti f I n s y) = lerayStepOne f (n : ℤ) y := by
    rw [hCanon]
    change c.hom (c.inv (lerayStepOne f (n : ℤ) y)) = _
    exact ConcreteCategory.congr_hom c.inv_hom_id _
  change lerayEdge f (n : ℤ) (c.hom (firstStepToBetti f I n s y)) = 0
  rw [hNorm]
  exact LinearMap.mem_ker.mp ((lerayStepOne_range_eq_ker_edge f (n : ℤ)) ▸
    (LinearMap.mem_range_self (lerayStepOne f (n : ℤ)).hom y))

#print axioms lerayEdge_zero_of_fibre_zero

end
end MumfordUpstream.CurveSmoothLerayEdge
