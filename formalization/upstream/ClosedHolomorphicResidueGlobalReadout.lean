import MumfordUpstream.ClosedHolomorphicResidueConstant
import MumfordUpstream.ClosedPushforwardCochainReadout
import MumfordUpstream.HypercohomologyCochainShift

/-! Global sections of the normalized residue line recover the ordinary
holomorphic class on the closed divisor with the same degree shift. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.DerivedNatIsoShift
open MumfordUpstream.HypercohomologyCochainShift
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.DerivedCompositeShift
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4150000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev LC (Z : TopCat.{0}) := (sheafForget Z).obj (locallyConstantSheaf Z)
local instance residueGlobalReadoutDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance residueGlobalReadoutGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance residueGlobalReadoutΓAdd (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance residueGlobalReadoutΓShift (X : TopCat.{0}) : (Γ X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γ X)
private abbrev Γd (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev S (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (A X) n
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n

variable (D : Over complexBase) [IsIntegral D.left] [Smooth D.hom]
private abbrev T := schemeComplexPointsFunctor.obj D
private abbrev L := positiveComplex (analyticOrdinaryHolomorphicCochains D)

private abbrev σ :=
  (((DerivedCategory.Plus.singleFunctors (A (T D))).shiftIso (-1 : ℤ) 1 0 (by decide)).app (LC (T D)))

private abbrev W := ((Γd (T D)).commShiftIso (-1 : ℤ)).hom.app ((S (T D) 0).obj (LC (T D)))
private abbrev τ := ((H 0).shiftIso (-1 : ℤ) 5 4 (by decide)).hom

theorem shiftedHolomorphicOrdinaryToLocallyConstant_readout :
    (H 5).map ((Γd (T D)).map (shiftedHolomorphicOrdinaryToLocallyConstant D).hom) ≫
      (H 5).map ((Γd (T D)).map (σ D).inv) ≫ (H 5).map (W D) ≫
      τ.app ((Γd (T D)).obj ((S (T D) 0).obj (LC (T D)))) =
    (hypercohomologyCochainShiftIso (Γ (T D)) (-1) 5 4 (by decide)).hom.app (L D) ≫
      (H 4).map ((Γd (T D)).map (holomorphicOrdinaryToLocallyConstant D).hom) := by
  let d := Γd (T D)
  let u := (holomorphicOrdinaryToLocallyConstant D).hom
  let v := (shiftFunctor (DerivedCategory.Plus (A (T D))) (-1 : ℤ)).map u
  let x := ((Q (T D)).commShiftIso (-1 : ℤ)).hom.app (L D)
  let q := ((d.commShiftIso (-1 : ℤ)).hom.app ((Q (T D)).obj (L D)))
  let p := (W D)
  let sh := shiftFunctor (DerivedCategory.Plus Ab) (-1 : ℤ)
  have hn : d.map v ≫ p = q ≫ sh.map (d.map u) := (d.commShiftIso (-1 : ℤ)).hom.naturality u
  have ht : (H 5).map (sh.map (d.map u)) ≫ τ.app (d.obj ((S (T D) 0).obj (LC (T D)))) =
      τ.app (d.obj ((Q (T D)).obj (L D))) ≫ (H 4).map (d.map u) := τ.naturality (d.map u)
  have hs : (shiftedHolomorphicOrdinaryToLocallyConstant D).hom ≫ (σ D).inv = x ≫ v := by
    simp only [shiftedHolomorphicOrdinaryToLocallyConstant,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
    rw [(σ D).hom_inv_id]
    exact congrArg (x ≫ ·) (Category.comp_id v)
  have hv : (H 5).map (d.map v) ≫ (H 5).map p ≫ τ.app (d.obj ((S (T D) 0).obj (LC (T D)))) =
      (H 5).map q ≫ τ.app (d.obj ((Q (T D)).obj (L D))) ≫ (H 4).map (d.map u) := by
    rw [← (H 5).map_comp_assoc,hn,(H 5).map_comp,Category.assoc,ht]
  have hp : (H 5).map (d.map (shiftedHolomorphicOrdinaryToLocallyConstant D).hom) ≫
      (H 5).map (d.map (σ D).inv) = (H 5).map (d.map x) ≫ (H 5).map (d.map v) := by
    rw [← (H 5).map_comp,← d.map_comp,hs,d.map_comp,(H 5).map_comp]
  have hσ := hypercohomologyCochainShiftIso_hom_app (Γ (T D)) (-1) 5 4 (by decide) (L D)
  change (H 5).map (d.map (shiftedHolomorphicOrdinaryToLocallyConstant D).hom) ≫
    (H 5).map (d.map (σ D).inv) ≫ (H 5).map p ≫ τ.app (d.obj ((S (T D) 0).obj (LC (T D)))) = _
  rw [← Category.assoc, hp, Category.assoc, hv, hσ]
  simp only [Category.assoc]
  rfl

variable {X : TopCat.{0}} (i : T D ⟶ X) (hi : Topology.IsClosedEmbedding i)
private abbrev P := TopCat.Sheaf.pushforward Ab i
local instance residueGlobalReadoutPushAdd : (P D i).Additive := ⟨by intros; rfl⟩
private abbrev K := (L D)⟦(-1 : ℤ)⟧
private abbrev C₁ := (S X 1).obj ((P D i).obj (LC (T D)))
private abbrev C₀ := (S (T D) 1).obj (LC (T D))
private abbrev a := (additiveClosedSingleTransport i hi 1).app (LC (T D))
private abbrev b := (derivedGlobalSectionsDirectImageIso i).hom

private theorem closedSingleΓ_readout :
    (derivedGlobalTopIso X).hom.app (C₁ D i) ≫ (additiveClosedSingleDerivedIso i hi 1).hom.app (LC (T D)) =
    (Γd X).map (a D i hi).inv ≫ (b D i).app (C₀ D) := by
  simp only [additiveClosedSingleDerivedIso,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,
    Functor.associator_hom_app,Functor.associator_inv_app,Category.id_comp,Category.comp_id,Category.assoc]
  rw [Iso.hom_inv_id_app_assoc]
  rfl

theorem closedShiftedHolomorphicToLocallyConstant_derivedΓ :
    (Γd X).map (closedShiftedHolomorphicToLocallyConstant D i hi).hom ≫
      (derivedGlobalTopIso X).hom.app (C₁ D i) ≫
      (additiveClosedSingleDerivedIso i hi 1).hom.app (LC (T D)) =
    (closedPushforwardHypercohomologyIso i hi (K D)).hom ≫
      (Γd (T D)).map (shiftedHolomorphicOrdinaryToLocallyConstant D).hom := by
  rw [closedSingleΓ_readout]
  let d := (P D i).rightDerivedFunctorPlus
  let g := Γd X
  let γ := Γd (T D)
  let α := (P D i).rightDerivedFunctorPlusUnit.app (K D)
  let h := (shiftedHolomorphicOrdinaryToLocallyConstant D).hom
  let u := (a D i hi).hom
  let v := (a D i hi).inv
  let b₀ := b D i
  have H₀ : g.map (d.map h) ≫ b₀.app (C₀ D) = b₀.app ((Q (T D)).obj (K D)) ≫ γ.map h :=
    b₀.naturality h
  have H₁ : g.map (closedShiftedHolomorphicToLocallyConstant D i hi).hom =
      g.map α ≫ g.map (d.map h) ≫ g.map u := by
    simp only [closedShiftedHolomorphicToLocallyConstant,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
    rfl
  rw [H₁,closedPushforwardHypercohomologyIso_hom]
  change (g.map α ≫ g.map (d.map h) ≫ g.map u) ≫ g.map v ≫ b₀.app _ =
    (g.map α ≫ b₀.app _) ≫ γ.map h
  simp only [Category.assoc]
  rw [← g.map_comp_assoc u v,(a D i hi).hom_inv_id,g.map_id,Category.id_comp,H₀]

theorem closedShiftedHolomorphicToLocallyConstant_global :
    (H 5).map ((Γd X).map (closedShiftedHolomorphicToLocallyConstant D i hi).hom) ≫
      (H 5).map ((derivedGlobalTopIso X).hom.app (C₁ D i)) ≫
      (additiveClosedSingleReadout i hi 1 4).hom.app (LC (T D)) =
    (H 5).map (closedPushforwardHypercohomologyIso i hi (K D)).hom ≫
      (hypercohomologyCochainShiftIso (Γ (T D)) (-1) 5 4 (by decide)).hom.app (L D) ≫
      (H 4).map ((Γd (T D)).map (holomorphicOrdinaryToLocallyConstant D).hom) := by
  let G := H 5
  let u := (Γd X).map (closedShiftedHolomorphicToLocallyConstant D i hi).hom
  let t := (derivedGlobalTopIso X).hom.app (C₁ D i)
  let w := (additiveClosedSingleDerivedIso i hi 1).hom.app (LC (T D))
  let p := (closedPushforwardHypercohomologyIso i hi (K D)).hom
  let v := (Γd (T D)).map (shiftedHolomorphicOrdinaryToLocallyConstant D).hom
  have h₀ : G.map u ≫ G.map t ≫ G.map w = G.map p ≫ G.map v := by
    rw [← G.map_comp, ← G.map_comp, closedShiftedHolomorphicToLocallyConstant_derivedΓ, G.map_comp]
  rw [additiveClosedSingleReadout_hom_app]
  change G.map u ≫ G.map t ≫ G.map w ≫ G.map ((Γd (T D)).map (σ D).inv) ≫
    G.map (W D) ≫ τ.app _ = _
  rw [reassoc_of% h₀, shiftedHolomorphicOrdinaryToLocallyConstant_readout]

#print axioms shiftedHolomorphicOrdinaryToLocallyConstant_readout
#print axioms closedShiftedHolomorphicToLocallyConstant_derivedΓ
#print axioms closedShiftedHolomorphicToLocallyConstant_global

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
