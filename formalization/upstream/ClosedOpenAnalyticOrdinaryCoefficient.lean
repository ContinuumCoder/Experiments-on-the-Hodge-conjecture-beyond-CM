import MumfordUpstream.ClosedOpenAlgebraicAdditiveIso
import MumfordUpstream.AnalyticClosedPushforwardUnderlyingUnit
import MumfordUpstream.ClosedPushforwardSquareOrdinaryReadout

/-! The closed direct image of an analytified module section commutes
with open restriction of the ambient algebraic scheme. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev F (X : Over complexBase) := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev M {X Y : Over complexBase} (f : X ⟶ Y) := Scheme.Modules.pushforward f.left
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X
private abbrev T (X : Over complexBase) := TopCat.of (schemeComplexPoints X)
private abbrev η (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction X).unit
private abbrev G (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev c {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) := additivePushforwardComposition f g
private abbrev τ {X Y : TopCat.{0}} {f g : X ⟶ Y} (e : f = g) :=
  eqToIso (congrArg (fun f => P f) e)

variable {X Y C D : Over complexBase}
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral D.left] [Smooth D.hom]
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y)
  (j : D ⟶ X) [IsClosedImmersion j.left] (u : D ⟶ C)
  (h : j.left ≫ f.left = u.left ≫ i.left)

private abbrev j₀ := schemeComplexPointsFunctor.map j
private abbrev e := Analytification.Base.analytificationMap_naturality j
private abbrev J := (c (j₀ j) (a X) ≪≫ τ (e j))
private abbrev ξ := ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso j
private abbrev r := (Scheme.Modules.restrictAdjunction f.left)

variable {A : C.left.Modules} {N : D.left.Modules} (m : A ⟶ (M u).obj N)
  {H : (T D).Sheaf Ab} (b : (G D).obj ((L D).obj N) ⟶ H)

private abbrev unitForget (U : Over complexBase) [IsIntegral U.left] [Smooth U.hom]
    (M : U.left.Modules) : (F U).obj M ⟶ (P (a U)).obj ((G U).obj ((L U).obj M)) :=
  (F U).map ((η U).app M)
private abbrev z : (P (g j)).obj ((F D).obj N) ⟶ (P (a X)).obj ((G X).obj ((L X).obj ((M j).obj N))) :=
  unitForget X ((M j).obj N)
private abbrev y : (G X).obj ((L X).obj ((M j).obj N)) ⟶
    (P (j₀ j)).obj ((G D).obj ((L D).obj N)) :=
  (G X).map ((ξ j).hom.app N)
private abbrev v := unitForget D N ≫ (P (a D)).map b
private abbrev b₁ := y j (N := N) ≫ (P (j₀ j)).map b
private abbrev z₀ := (r f).homEquiv _ _ (closedOpenModuleDirectImage f i.left j.left u.left h m)
private abbrev hp₀ : (a D ≫ g j) ≫ g f = (a D ≫ g u) ≫ g i := by
  have h₁ : g j ≫ g f = g u ≫ g i := congrArg (fun a : D.left ⟶ Y.left => a.base) h
  exact (Category.assoc _ _ _).trans ((congrArg (a D ≫ ·) h₁).trans (Category.assoc _ _ _).symm)

private theorem composeClosedReadoutPost {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {X : C ⥤ D} {Y : D ⥤ F} {U : C ⥤ E} {V : E ⥤ F} {W : C ⥤ F}
    (ϵ : X ⋙ Y ≅ W) (ζ : U ⋙ V ≅ W) {A : D} {B : E} {G H : C}
    (z : V.obj B ⟶ Y.obj A) (s : A ⟶ X.obj G) (q : B ⟶ U.obj G) (b : G ⟶ H)
    (hs : z ≫ Y.map s ≫ ϵ.hom.app G = V.map q ≫ ζ.hom.app G) :
    z ≫ Y.map (s ≫ X.map b) ≫ ϵ.hom.app H =
      V.map (q ≫ U.map b) ≫ ζ.hom.app H := by
  have hϵ := ϵ.hom.naturality b
  have hζ := ζ.hom.naturality b
  change Y.map (X.map b) ≫ ϵ.hom.app H = ϵ.hom.app G ≫ W.map b at hϵ
  change V.map (U.map b) ≫ ζ.hom.app H = ζ.hom.app G ≫ W.map b at hζ
  simp only [Functor.map_comp,Category.assoc]
  rw [hϵ,hζ,← Category.assoc (Y.map s),← Category.assoc z,hs,Category.assoc]

private theorem closedUnit_normalized :
    z j (N := N) ≫ (P (a X)).map (b₁ j b) ≫ (J j).hom.app H =
    (P (g j)).map (v b) ≫ (c (a D) (g j)).hom.app H := by
  let q := unitForget D N
  have h₀ := analyticClosedPushforwardUnderlyingUnit j N
  change z j (N := N) ≫ (P (a X)).map (y j (N := N)) ≫
    (J j).hom.app ((G D).obj ((L D).obj N)) =
    (P (g j)).map q ≫ (c (a D) (g j)).hom.app ((G D).obj ((L D).obj N)) at h₀
  exact composeClosedReadoutPost (J j) (c (a D) (g j)) (z j (N := N)) (y j (N := N)) q b h₀

private theorem closedUnit_transport_outer
    (hP : j₀ j ≫ (a X ≫ g f) = (a D ≫ g u) ≫ g i) :
    (P (g f)).map (z j (N := N)) ≫
      (c (a X) (g f)).hom.app ((G X).obj ((L X).obj ((M j).obj N))) ≫
      (P (a X ≫ g f)).map (b₁ j b) ≫
      (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).hom.app H =
    (P (g f)).map ((P (g j)).map (v b) ≫ (c (a D) (g j)).hom.app H) ≫
      (c (a D ≫ g j) (g f) ≪≫ τ (hp₀ f i j u h)).hom.app H := by
  let z' := z j (N := N)
  let b' := b₁ j b
  let V := (G X).obj ((L X).obj ((M j).obj N))
  let ev : (j₀ j ≫ a X) ≫ g f = (a D ≫ g u) ≫ g i :=
    (Category.assoc _ _ _).trans hP
  have hC := additivePushforwardComposition_readout_reindex (j₀ j) (a X) (g f) rfl hP z' b'
  have hC' : (P (g f)).map z' ≫ (c (a X) (g f)).hom.app V ≫
      (P (a X ≫ g f)).map b' ≫ (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).hom.app H =
    (P (g f)).map (z' ≫ (P (a X)).map b' ≫ (c (j₀ j) (a X)).hom.app H) ≫
      (c (j₀ j ≫ a X) (g f) ≪≫ τ ev).hom.app H := by
    exact hC
  rw [hC']
  have hp : (congrArg (· ≫ g f) (e j)).trans (hp₀ f i j u h) = ev := Subsingleton.elim _ _
  have ht := additivePushforwardComposition_transport_outer (e j) (g f) (hp₀ f i j u h) H
  rw [hp] at ht
  rw [← ht,← Functor.map_comp_assoc]
  exact congrArg (fun w => (P (g f)).map w ≫ (c (a D ≫ g j) (g f) ≪≫ τ (hp₀ f i j u h)).hom.app H)
    (closedUnit_normalized j b)

theorem closedOpenAnalyticOrdinaryCoefficient
    (hP : j₀ j ≫ (a X ≫ g f) = (a D ≫ g u) ≫ g i) :
    (F Y).map (z₀ f i j u h m ≫ (M f).map ((η X).app ((M j).obj N))) ≫
      (P (a X ≫ g f)).map (b₁ j b) ≫
      (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).hom.app H =
    (P (g i)).map ((F C).map m ≫ (P (g u)).map (v b) ≫ (c (a D) (g u)).hom.app H) ≫
      (c (a D ≫ g u) (g i)).hom.app H := by
  let q := (F C).map m
  let d := closedOpenAlgebraicAdditiveIso f i.left j.left u.left h
  let V := (G X).obj ((L X).obj ((M j).obj N))
  let b₀ := (P (a X ≫ g f)).map (b₁ j b) ≫ (c (j₀ j) (a X ≫ g f) ≪≫ τ hP).hom.app H
  let g₀ := (M f).map ((η X).app ((M j).obj N))
  have hZ := closedOpenModuleDirectImage_adjunct_forget f i.left j.left u.left h m
  have hU := closedUnit_transport_outer f i j u h b hP
  have ho := closedPushforwardSquare_ordinaryReadout (a D) (g u) (g i) (g j) (g f)
    (congrArg (fun a : D.left ⟶ Y.left => a.base) h.symm) (v b) (hp₀ f i j u h)
  have hId : (c (a X) (g f)).hom.app V = 𝟙 _ := rfl
  have hComp : (F Y).map g₀ ≫ b₀ =
      (P (g f)).map (z j (N := N)) ≫ (c (a X) (g f)).hom.app V ≫ b₀ :=
    congrArg ((P (g f)).map (z j (N := N)) ≫ ·) ((Category.id_comp b₀).symm.trans
      (congrArg (· ≫ b₀) hId.symm))
  change (F Y).map (z₀ f i j u h m ≫ g₀) ≫ b₀ = _
  have hFact := congrArg (· ≫ b₀) ((F Y).map_comp (z₀ f i j u h m) g₀)
  refine hFact.trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg₂ (· ≫ ·) hZ (hComp.trans hU)).trans ?_
  have hDiag := (Category.assoc _ _ _).trans (congrArg ((P (g i)).map q ≫ ·) ho)
  exact hDiag.trans (((P (g i)).map_comp_assoc q _ _).symm)

#print axioms closedOpenAnalyticOrdinaryCoefficient

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

