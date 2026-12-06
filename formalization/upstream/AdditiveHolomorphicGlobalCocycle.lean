import MumfordUpstream.AdditiveHolomorphicOrdinaryCochain
import MumfordUpstream.DerivedSingleAdditiveReadout

/-! The analytic additive cocycle attached to an actual holomorphic
form, with its original cochain coefficient and cohomology class. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.DerivedExactCochainReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev UC : C ⥤ A := forget₂ _ _
private abbrev S (T : TopCat.{0}) := Sheaf (Opens.grothendieckTopology T) A
private abbrev Γ₀ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (S T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (Γ₀ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive

variable (T : TopCat.{0}) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
  [FiniteDimensional ℝ F] [MetrizableSpace T] [StronglyLocallyContractibleSpace T]

private abbrev G := Holomorphic.DeRhamComplex.complex F T
private abbrev U := (G T F).extend E
private abbrev C₀ := (UC.mapHomologicalComplex (.up ℤ)).obj (U T F)
private abbrev W₀ := ((Γ₀ T).mapCochainComplexPlus.obj (additiveHolomorphicPlus T F)).obj
private abbrev f := holomorphicGlobalAdditiveCochainSections T F
private abbrev η (n : ℕ) : E.f n = (n : ℤ) := by simp [E]

def additiveGlobalHolomorphicCocycle (n : ℕ) (z : Representatives.cochainCocycles (G T F) n) :
    (W₀ T F).cycles (n : ℤ) :=
  let a := ((G T F).sc n).moduleCatCyclesIso.inv z
  let b := ((G T F).extendCyclesIso E (η n)).inv a
  let c := (((U T F).sc (n : ℤ)).mapCyclesIso UC).inv b
  cyclesMap (f T F) (n : ℤ) c

private theorem extendedCocycle_section (n : ℕ) (z : Representatives.cochainCocycles (G T F) n) :
    ((U T F).iCycles (n : ℤ)) (((G T F).extendCyclesIso E (η n)).inv
      (((G T F).sc n).moduleCatCyclesIso.inv z)) = ((G T F).extendXIso E (η n)).inv z.val := by
  let e := (G T F).extendCyclesIso E (η n)
  let t := (G T F).extendXIso E (η n)
  let a := ((G T F).sc n).moduleCatCyclesIso.inv z
  have h : e.inv ≫ (U T F).iCycles (n : ℤ) = (G T F).iCycles n ≫ t.inv :=
    extendCyclesIso_inv_iCycles (G T F) E (η n)
  have h' := ConcreteCategory.congr_hom ((G T F).sc n).moduleCatCyclesIso_inv_iCycles z
  exact (ConcreteCategory.congr_hom h a).trans (congrArg t.inv h')

theorem additiveGlobalHolomorphicCocycle_section (n : ℕ) (z : Representatives.cochainCocycles (G T F) n) :
    (W₀ T F).iCycles (n : ℤ) (additiveGlobalHolomorphicCocycle T F n z) =
    (f T F).f (n : ℤ) (((G T F).extendXIso E (η n)).inv z.val) := by
  let a := ((G T F).sc n).moduleCatCyclesIso.inv z
  let b := ((G T F).extendCyclesIso E (η n)).inv a
  let c := (((U T F).sc (n : ℤ)).mapCyclesIso UC).inv b
  have hc : (C₀ T F).iCycles (n : ℤ) c = ((G T F).extendXIso E (η n)).inv z.val := by
    have h := mapCyclesIso_inv_iCycles UC ((U T F).sc (n : ℤ))
    exact (ConcreteCategory.congr_hom h b).trans (extendedCocycle_section T F n z)
  have h := ConcreteCategory.congr_hom (cyclesMap_i (f T F) (n : ℤ)) c
  exact h.trans (congrArg ((f T F).f (n : ℤ)) hc)

theorem additiveGlobalHolomorphicCocycle_class (n : ℕ) (z : Representatives.cochainCocycles (G T F) n) :
    (W₀ T F).homologyπ (n : ℤ) (additiveGlobalHolomorphicCocycle T F n z) =
    (DerivedCategory.homologyFunctorFactors A (n : ℤ)).hom.app (W₀ T F)
      (holomorphicClassToAdditiveOrdinarySections T F n (Representatives.cochainClass (G T F) n z)) := by
  let a := ((G T F).sc n).moduleCatCyclesIso.inv z
  let b := ((G T F).extendCyclesIso E (η n)).inv a
  let c := (((U T F).sc (n : ℤ)).mapCyclesIso UC).inv b
  let r := Representatives.cochainClass (G T F) n z
  let j := (G T F).extendHomologyIso E (η n)
  let k := (((U T F).sc (n : ℤ)).mapHomologyIso UC).inv
  have hb : (U T F).homologyπ (n : ℤ) b = j.inv r := by
    have h : ((G T F).extendCyclesIso E (η n)).inv ≫ (U T F).homologyπ (n : ℤ) =
        (G T F).homologyπ n ≫ j.inv := by
      apply (cancel_mono j.hom).mp
      rw [Category.assoc,homologyπ_extendHomologyIso_hom,Iso.inv_hom_id_assoc,Category.assoc,j.inv_hom_id,Category.comp_id]
    exact (ConcreteCategory.congr_hom h a).trans
      (congrArg j.inv (Representatives.cochainClass_eq_homologyπ (G T F) n z).symm)
  have hc : (C₀ T F).homologyπ (n : ℤ) c = k (j.inv r) := by
    have h := mapCyclesIso_inv_homologyπ UC ((U T F).sc (n : ℤ))
    exact (ConcreteCategory.congr_hom h b).trans (congrArg k hb)
  have hv := ConcreteCategory.congr_hom (homologyπ_naturality (f T F) (n : ℤ)).symm c
  have hu := ConcreteCategory.congr_hom (holomorphicClassToAdditiveOrdinarySections_homology T F n) r
  exact hv.trans ((congrArg (homologyMap (f T F) (n : ℤ)) hc).trans hu.symm)

#print axioms additiveGlobalHolomorphicCocycle_section
#print axioms additiveGlobalHolomorphicCocycle_class

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
