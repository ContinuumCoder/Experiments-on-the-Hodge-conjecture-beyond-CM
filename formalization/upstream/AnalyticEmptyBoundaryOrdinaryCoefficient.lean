import MumfordUpstream.AnalyticUnitBoundaryRemoval
import MumfordUpstream.OrdinaryAnalyticDirectCoefficient

/-! Inserting a unit Cartier boundary and removing it after
analytification leaves the ordinary exterior realization. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AnalyticPoleComplementMap
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
  {J : X.left.IdealSheafData}
  (hJ : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι))
  (h : J = ⊤) (q : ℕ)

private abbrev A := StructureMorphism.holomorphicModuleAnalytificationAdjunction X
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev R := StructureMorphism.holomorphicModuleDirectImage X
private abbrev A₀ := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev A₁ := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (Analytification.Base.analytificationMap X)
private abbrev e := analyticEmptyBoundaryUnitIso (X := X) hJ h q
private abbrev o := Analytification.Term.analytifiedExteriorHolomorphicIso X q
private abbrev z := (ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel X)
  (schemeComplexPoints X) q).hom

def analyticEmptyBoundaryOrdinaryUnderlying :=
  (A₁ X).map ((e X hJ h q).inv ≫ (o X q).hom) ≫ z X q

private theorem removeAfterUnit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (A : L ⊣ R) {U V : C} {W : D}
    (f : U ⟶ V) (e : L.obj U ≅ L.obj V) (he : L.map f = e.hom) (w : L.obj U ⟶ W) :
    (f ≫ A.unit.app V) ≫ R.map (e.inv ≫ w) = A.unit.app U ≫ R.map w := by
  have hn : f ≫ A.unit.app V = A.unit.app U ≫ R.map (L.map f) :=
    A.unit.naturality f
  rw [hn,Category.assoc,← R.map_comp,he,Iso.hom_inv_id_assoc]

theorem ordinaryUnit_emptyBoundary_cancel :
    (A₀ X).map (regularToCartierLogModule X J.subschemeι q hJ ≫
      (A X).unit.app (cartierLogModule X J.subschemeι q hJ)) ≫
      (P X).map (analyticEmptyBoundaryOrdinaryUnderlying X hJ h q) =
    ordinaryAnalyticExteriorUnit X q := by
  let f := regularToCartierLogModule X J.subschemeι q hJ
  let v := (e X hJ h q).inv ≫ (o X q).hom
  let z₀ := z X q
  let A' := A X
  let η' := A'.unit.app (cartierLogModule X J.subschemeι q hJ)
  let η := A'.unit.app (exteriorModuleSheaf X q)
  have ht := removeAfterUnit A' f (e X hJ h q) rfl (o X q).hom
  change (A₀ X).map (f ≫ η') ≫ (P X).map ((A₁ X).map v ≫ z₀) = _
  rw [(P X).map_comp]
  change (A₀ X).map (f ≫ η') ≫ (A₀ X).map ((R X).map v) ≫ _ = _
  rw [← (A₀ X).map_comp_assoc,ht]
  rfl

#print axioms ordinaryUnit_emptyBoundary_cancel

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

