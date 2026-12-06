import MumfordUpstream.CurveBlochSrinivasConiveau
import MumfordUpstream.MumfordNativeCycleHodge
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution

/-! Compute the degree-four action of one diagonal component on a
smooth resolution of its cycle support. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.GeometricCorrespondences
  (nativeProduct nativeProductFst nativeProductSnd nativeProduct_dim evenPushforward_eq_native)
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Products.CupCohomology OAI.AlgebraicTopology.Products.CupCohomologyAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable (X : Variety) (hX : X.complexDimension = 4)

private abbrev P := nativeProduct X X
private abbrev p₁ := nativeProductFst X X
private abbrev p₂ := nativeProductSnd X X

private theorem productDimension (hX : X.complexDimension = 4) : (P X).complexDimension = 8 :=
  (nativeProduct_dim X X).trans (by omega)

theorem resolvedFourfoldCorrespondenceActions {d : ℕ} (hd : d = 4) (Z : DimensionCycleSupport (P X) d) :
    ∃ (R : Variety) (f g : R.toOver ⟶ X.toOver) (hR : R.complexDimension = 4),
      (∀ x : R.analyticSpace, pointsMap g x ∈ pointsMap (p₂ X) '' range Z.analyticInclusion) ∧
      (∀ x : X.rationalCohomology 4, pushforward (p₂ X) (d + d + 4) 4 4
        (by rw [productDimension X hX]; omega) (by omega)
        (singularCohomologyCup (R := ℚ) (TopCat.of (P X).analyticSpace) (d + d) 4
          Z.rationalCycleClass (pullback (p₁ X) 4 x)) =
        pushforward g 4 4 4 (by omega) (by omega) (pullback f 4 x)) ∧
      (∀ x : X.rationalCohomology 2, pushforward (p₂ X) (d + d + 2) 2 6
        (by rw [productDimension X hX]; omega) (by omega)
        (singularCohomologyCup (R := ℚ) (TopCat.of (P X).analyticSpace) (d + d) 2
          Z.rationalCycleClass (pullback (p₁ X) 2 x)) =
        pushforward g 2 2 6 (by omega) (by omega) (pullback f 2 x)) := by
  subst d
  obtain ⟨R,j,hj,hRes,hR⟩ := cycleSupport_has_resolution
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z
  have hP : (P X).complexDimension = 8 := productDimension X hX
  have hdim : R.complexDimension = 4 := by omega
  have hCl : Z.rationalCycleClass = pushforward j 0 8 8 (by omega) (by omega) (UnitCap.cohomologyUnit R) := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClass_eq_geometric]
    exact (OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution.Construction.cycleClass_of_resolution
      Z j hj hRes hR).trans (DFunLike.congr_fun (evenPushforward_eq_native j hj 0 4 8 hR (by omega) (by omega)) _)
  refine ⟨R,j ≫ p₁ X,j ≫ p₂ X,hdim,?_,?_,?_⟩
  · intro x
    obtain ⟨q,hq,hOver,_,_⟩ := hRes
    let Q := Over.mk Z.structureMap
    let k : Q ⟶ (P X).toOver := Over.homMk Z.inclusion rfl
    let u : R.toOver ⟶ Q := Over.homMk q hOver
    have he : u ≫ k = j := Over.OverMorphism.ext hq
    refine ⟨schemeComplexPoints.map k (schemeComplexPoints.map u x),⟨schemeComplexPoints.map u x,rfl⟩,?_⟩
    change schemeComplexPoints.map (p₂ X) (schemeComplexPoints.map k (schemeComplexPoints.map u x)) =
      schemeComplexPoints.map (j ≫ p₂ X) x
    exact calc
      schemeComplexPoints.map (p₂ X) (schemeComplexPoints.map k (schemeComplexPoints.map u x)) =
          schemeComplexPoints.map ((u ≫ k) ≫ p₂ X) x := by
            rw [schemeComplexPoints.map_comp, schemeComplexPoints.map_comp]
      _ = _ := by rw [he]
  · intro x
    have hUnit (a : R.rationalCohomology 4) :
        singularCohomologyCup (R := ℚ) (TopCat.of R.analyticSpace) 0 4 (UnitCap.cohomologyUnit R) a = a :=
      cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of R.analyticSpace)) (p := 4) a
    rw [hCl,← pushforward_cup_pullback j 0 8 4 4 (by omega) (by omega) (by omega) (by omega),
      hUnit, pushforward_comp_eval, pullback_comp_eval]
  · intro x
    have hUnit (a : R.rationalCohomology 2) :
        singularCohomologyCup (R := ℚ) (TopCat.of R.analyticSpace) 0 2 (UnitCap.cohomologyUnit R) a = a :=
      cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of R.analyticSpace)) (p := 2) a
    rw [hCl,← pushforward_cup_pullback j 0 8 2 6 (by omega) (by omega) (by omega) (by omega),
      hUnit, pushforward_comp_eval, pullback_comp_eval]

theorem resolvedFourfoldCorrespondenceAction {d : ℕ} (hd : d = 4) (Z : DimensionCycleSupport (P X) d) :
    ∃ (R : Variety) (f g : R.toOver ⟶ X.toOver) (hR : R.complexDimension = 4),
      (∀ x : R.analyticSpace, pointsMap g x ∈ pointsMap (p₂ X) '' range Z.analyticInclusion) ∧
      ∀ x : X.rationalCohomology 4, pushforward (p₂ X) (d + d + 4) 4 4
        (by rw [productDimension X hX]; omega) (by omega)
        (singularCohomologyCup (R := ℚ) (TopCat.of (P X).analyticSpace) (d + d) 4
          Z.rationalCycleClass (pullback (p₁ X) 4 x)) =
        pushforward g 4 4 4 (by omega) (by omega) (pullback f 4 x) := by
  obtain ⟨R,f,g,hR,hRange,hAct,_⟩ := resolvedFourfoldCorrespondenceActions X hX hd Z
  exact ⟨R,f,g,hR,hRange,hAct⟩

#print axioms resolvedFourfoldCorrespondenceActions

end

end Mumford.Betti
