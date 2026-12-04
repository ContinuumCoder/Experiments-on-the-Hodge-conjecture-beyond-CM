import MumfordUpstream.CurveTransposeComposition

/-! # Exact traces of the individual sheets of a curve correspondence -/

namespace MumfordUpstream.CurveFiberCycleTrace

open CategoryTheory CartesianMonoidalCategory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Betti Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

section Sections

variable {F T : Mumford.Betti.Variety} (pr : T.toOver ⟶ F.toOver)
  (hdim : T.complexDimension = F.complexDimension + 1)

/-- The actual rational cycle in the product obtained by placing a fibre
cycle on the section defined by a given sheet. -/
def sectionCycle (s : F.toOver ⟶ T.toOver) (c : ℕ) (z : RationalDimensionCycle F c) :
    RationalDimensionCycle T (c + 1) :=
  Cycles.Functoriality.UnitCap.cyclePushforward s
    (projectiveMap_isProper s)
    c (c + 1) (by omega) z

/-- The fibrewise Gysin action of a single sheet has multiplicity one.
The map is the native proper Betti pushforward of the actual cycle placed
on that section, and its value is the original surface cycle class. -/
theorem pushforward_sectionCycle (s : F.toOver ⟶ T.toOver)
    (hs : s ≫ pr = 𝟙 F.toOver) (c n : ℕ) (hF : c + c + n = 2 * F.complexDimension)
    (z : RationalDimensionCycle F c) :
    pushforward pr ((c + 1) + (c + 1)) (c + c) n (by omega) hF
      (T.rationalCycleClass (c + 1) (sectionCycle hdim s c z)) =
    F.rationalCycleClass c z := by
  let hsProper := projectiveMap_isProper s
  let hdeg : c + T.complexDimension = c + 1 + F.complexDimension := by omega
  have hclass := Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    s hsProper c (c + 1) hdeg z
  have hpush := Mumford.GeometricCorrespondences.evenPushforward_eq_native
    s hsProper c (c + 1) n hdeg hF (by omega)
  have H : T.rationalCycleClass (c + 1) (sectionCycle hdim s c z) =
      pushforward s (c + c) ((c + 1) + (c + 1)) n hF (by omega) (F.rationalCycleClass c z) := by
    simp only [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    change T.geometricCycleClassMap (c + 1)
      (Cycles.Functoriality.UnitCap.cyclePushforward s hsProper c (c + 1) hdeg z) = _
    rw [hclass, hpush]
  rw [H]
  rw [pushforward_comp_eval, hs, pushforward_id]

/-- The fibrewise trace for a finite cover sends a vector of sheet
coefficients to the corresponding rational combination of surface classes.
In particular the normalization introduces no scalar depending on the cover. -/
theorem pushforward_sum_sectionCycles {ι : Type} [Fintype ι]
    (s : ι → (F.toOver ⟶ T.toOver)) (hs : ∀ a, s a ≫ pr = 𝟙 F.toOver)
    (c n : ℕ) (hF : c + c + n = 2 * F.complexDimension)
    (z : ι → RationalDimensionCycle F c) (v : ι → ℚ) :
    pushforward pr ((c + 1) + (c + 1)) (c + c) n (by omega) hF
      (T.rationalCycleClass (c + 1) (∑ a, v a • sectionCycle hdim (s a) c (z a))) =
    ∑ a, v a • F.rationalCycleClass c (z a) := by
  simp only [map_sum, map_smul, pushforward_sectionCycle pr hdim _ (hs _) c n hF]

end Sections

/-- The scheme morphism placing a fibre over an actual complex-valued
point of the compact covering curve. -/
def pointSection {C F : Mumford.Betti.Variety}
    (x : ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints C.toOver) :
    F.toOver ⟶ (nativeProduct C F).toOver := by
  let b : F.toOver ⟶ Over.mk (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase) :=
    Over.homMk F.structureMap (Category.comp_id _)
  exact lift (b ≫ x) (𝟙 F.toOver)

theorem pointSection_second {C F : Mumford.Betti.Variety}
    (x : ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints C.toOver) :
    pointSection (F := F) x ≫ nativeProductSnd C F = 𝟙 F.toOver := by
  unfold pointSection
  apply lift_snd

/-- For a surface cycle in a fourfold fibre, an actual complex point of a
projective curve contributes that cycle class with coefficient one. -/
theorem pushforward_pointSheet {C F : Mumford.Betti.Variety}
    (hC : C.complexDimension = 1) (hF : F.complexDimension = 4)
    {ι : Type} [Fintype ι]
    (x : ι → ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints C.toOver)
    (z : ι → RationalDimensionCycle F 2) (v : ι → ℚ) :
    let h := (nativeProduct_dim C F).trans (by rw [hC, Nat.add_comm])
    pushforward (nativeProductSnd C F) 6 4 4 (by omega) (by omega)
      ((nativeProduct C F).rationalCycleClass 3
        (∑ a, v a • sectionCycle h (pointSection (F := F) (x a)) 2 (z a))) =
      ∑ a, v a • F.rationalCycleClass 2 (z a) := by
  dsimp only
  exact pushforward_sum_sectionCycles (nativeProductSnd C F) _ _
    (fun a => pointSection_second (x a)) 2 4 (by omega) z v

#print axioms pushforward_sectionCycle
#print axioms pushforward_sum_sectionCycles
#print axioms pushforward_pointSheet

end

end MumfordUpstream.CurveFiberCycleTrace
