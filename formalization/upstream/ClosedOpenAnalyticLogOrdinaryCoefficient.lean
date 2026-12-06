import MumfordUpstream.ClosedOpenAnalyticOrdinaryCoefficient
import MumfordUpstream.AnalyticEmptyBoundaryOrdinaryCoefficient
import MumfordUpstream.CartierLogAnalyticOpenCoefficient
import MumfordUpstream.ClosedLogCoefficientStructureChange
import MumfordUpstream.AnalyticEmptyBoundaryPushforwardMap

/-! On a clean open of the closed divisor, the analytic coefficient
first restricts its Cartier logarithmic form and then reads the
ordinary exterior form. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev F (X : Over complexBase) := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev M {X Y : Over complexBase} (f : X ⟶ Y) := Scheme.Modules.pushforward f.left
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X
private abbrev η (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction X).unit
private abbrev G (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev c {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) := additivePushforwardComposition f g
private abbrev τ {X Y : TopCat.{0}} {f g : X ⟶ Y} (e : f = g) := eqToIso (congrArg (fun f => P f) e)
private abbrev Inv {X : Scheme.{0}} (J : X.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

variable {X Y C D : Over complexBase}
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral D.left] [Smooth D.hom]
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y)
  (j : D ⟶ X) [IsClosedImmersion j.left] (u : D ⟶ C) [IsOpenImmersion u.left]
  (h : j.left ≫ f.left = u.left ≫ i.left)
  {I : C.left.IdealSheafData} {J : D.left.IdealSheafData}
  (hI : Inv I) (hJ : Inv J) (hJ₀ : J = ⊤)
  (hDisjoint : ∀ x : I.subscheme, I.subschemeι x ∉ u.left.opensRange) (q : ℕ)

private abbrev j₀ := schemeComplexPointsFunctor.map j
private abbrev Q := cartierLogAlgebraicComplementMap u I.subschemeι q hI hDisjoint
private abbrev N := cartierLogModule D J.subschemeι q hJ
private abbrev r := regularToCartierLogModule D J.subschemeι q hJ
private abbrev m := Q u hI hDisjoint q ≫ (M u).map (r hJ q)
private abbrev z := (Scheme.Modules.restrictAdjunction f.left).homEquiv _ _
  (closedOpenModuleDirectImage f i.left j.left u.left h (m u hI hJ hDisjoint q))
private abbrev b := analyticEmptyBoundaryOrdinaryUnderlying D hJ hJ₀ q
private abbrev b₁ := (G X).map ((ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso j).hom.app (N hJ q)) ≫
  (P (j₀ j)).map (b hJ hJ₀ q)

private theorem closedLogUnitCancel :
    (F C).map (m u hI hJ hDisjoint q) ≫ (P (g u)).map
      ((F D).map ((η D).app (N hJ q)) ≫ (P (a D)).map (b hJ hJ₀ q)) ≫
      (c (a D) (g u)).hom.app _ = cartierLogAnalyticOpenCoefficient u I.subschemeι hI hDisjoint q := by
  let u₀ := Q u hI hDisjoint q
  let v₀ := r hJ q
  let z₀ := (F D).map ((η D).app (N hJ q))
  let s₀ := (P (a D)).map (b hJ hJ₀ q)
  let t := (P (g u)).map (ordinaryAnalyticExteriorUnit D q)
  let v := (c (a D) (g u)).hom.app ((analyticOrdinaryHolomorphicCochains D).X q)
  have hV : (F D).map v₀ ≫ z₀ ≫ s₀ = ordinaryAnalyticExteriorUnit D q := by
    have h := ordinaryUnit_emptyBoundary_cancel D hJ hJ₀ q
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ s₀) ((F D).map_comp v₀ ((η D).app (N hJ q))).symm)).trans h
  change (F C).map (u₀ ≫ (M u).map v₀) ≫ (P (g u)).map (z₀ ≫ s₀) ≫ v =
    (F C).map u₀ ≫ t ≫ v
  rw [(F C).map_comp,Category.assoc]
  change (F C).map u₀ ≫ (P (g u)).map ((F D).map v₀) ≫ (P (g u)).map (z₀ ≫ s₀) ≫ v = _
  rw [← (P (g u)).map_comp_assoc,hV]

theorem closedOpenAnalyticLogOrdinaryCoefficient
    (hP : j₀ j ≫ (a X ≫ g f) = (a D ≫ g u) ≫ g i) :
    (F Y).map (z f i j u h hI hJ hDisjoint q ≫ (M f).map ((η X).app ((M j).obj (N hJ q)))) ≫
      (P (a X ≫ g f)).map (b₁ j hJ hJ₀ q) ≫
      (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).hom.app _ =
    (P (g i)).map (cartierLogAnalyticOpenCoefficient u I.subschemeι hI hDisjoint q) ≫
      (c (a D ≫ g u) (g i)).hom.app _ := by
  have h₀ := closedOpenAnalyticOrdinaryCoefficient f i j u h
    (m u hI hJ hDisjoint q) (b hJ hJ₀ q) hP
  exact h₀.trans (congrArg (fun t => (P (g i)).map t ≫ (c (a D ≫ g u) (g i)).hom.app _)
    (closedLogUnitCancel u hI hJ hJ₀ hDisjoint q))

private theorem readAfterIso_cancel {C : Type*} [Category C] {A B D : C}
    (u : A ⟶ B) (e : B ≅ D) (d : A ⟶ D) (h : u ≫ e.hom = d) :
    u = d ≫ e.inv := by
  rw [← h,Category.assoc,e.hom_inv_id,Category.comp_id]

theorem closedOpenAnalyticLogOrdinaryCoefficient_normalized
    (hP : j₀ j ≫ (a X ≫ g f) = (a D ≫ g u) ≫ g i) :
    (F Y).map (z f i j u h hI hJ hDisjoint q ≫ (M f).map ((η X).app ((M j).obj (N hJ q)))) ≫
      (P (a X ≫ g f)).map (b₁ j hJ hJ₀ q) =
    closedLogCoefficientInAmbient i u j (a X ≫ g f) hP hI hDisjoint q := by
  let e := (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).app ((analyticOrdinaryHolomorphicCochains D).X q)
  let h := closedOpenAnalyticLogOrdinaryCoefficient f i j u h hI hJ hJ₀ hDisjoint q hP
  exact (readAfterIso_cancel _ e _ ((Category.assoc _ _ _).trans h)).trans (Category.assoc _ _ _)

theorem closedOpenAnalyticLogOrdinaryCoefficient_normalized_unitIso
    (hP : j₀ j ≫ (a X ≫ g f) = (a D ≫ g u) ≫ g i) :
    (F Y).map (z f i j u h hI hJ hDisjoint q ≫ (M f).map ((η X).app ((M j).obj (N hJ q)))) ≫
      (P (a X ≫ g f)).map
        ((G X).map ((ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso j).hom.app (N hJ q)) ≫
          (analyticPushforwardEmptyBoundaryRemoval j hJ hJ₀ q).hom) =
    closedLogCoefficientInAmbient i u j (a X ≫ g f) hP hI hDisjoint q := by
  rw [analyticPushforwardEmptyBoundaryRemoval_hom_eq_map]
  exact closedOpenAnalyticLogOrdinaryCoefficient_normalized f i j u h hI hJ hJ₀ hDisjoint q hP

#print axioms closedOpenAnalyticLogOrdinaryCoefficient
#print axioms closedOpenAnalyticLogOrdinaryCoefficient_normalized
#print axioms closedOpenAnalyticLogOrdinaryCoefficient_normalized_unitIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

