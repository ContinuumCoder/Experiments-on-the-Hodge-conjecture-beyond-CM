import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.ExteriorCoefficientPrecomposition

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

private abbrev G (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev P {X Y : Scheme.{0}} (j : X ⟶ Y) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} j.base

def additiveSheafTopSectionValue {X : TopCat.{0}}
    {A B : TopCat.Sheaf AddCommGrpCat.{0} X} (m : A ⟶ B) (u : A.obj.obj (op ⊤)) : B.obj.obj (op ⊤) :=
  m.hom.app (op ⊤) u

/-- Underlying additive morphism obtained from a module coefficient on an open. -/
def exteriorOpenModuleReadout {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) : (G Y).obj M ⟶ V :=
  precomposeExteriorCoefficient (G Y) s ((P j).map a ≫ t)

def exteriorOpenModuleTopValue {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (u : Γ(M,⊤)) : V.obj.obj (op ⊤) :=
  t.hom.app (op ⊤) (a.hom.app (op ⊤) (s.app ⊤ u))

theorem exteriorOpenModuleTopValue_read {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V)
    (e : V.obj.obj (op ⊤) → U.obj.obj (op ⊤))
    (ht : ∀ w : U.obj.obj (op ⊤), e (t.hom.app (op ⊤) w) = w)
    (u : Γ(M,⊤)) : e (exteriorOpenModuleTopValue j s a t u) = a.hom.app (op ⊤) (s.app ⊤ u) :=
  ht (a.hom.app (op ⊤) (s.app ⊤ u))

#print axioms exteriorOpenModuleTopValue_read

theorem exteriorOpenModuleReadout_app_top {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (u : Γ(M,⊤)) :
    (exteriorOpenModuleReadout j s a t).hom.app (op ⊤) u =
      t.hom.app (op ⊤) (a.hom.app (op ⊤) (s.app ⊤ u)) := rfl

#print axioms exteriorOpenModuleReadout_app_top

theorem exteriorOpenModuleReadout_app_top_of_eq {X Y : Scheme.{0}} (j : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (m : (G Y).obj M ⟶ V)
    (hm : m = exteriorOpenModuleReadout j s a t) (u : Γ(M,⊤)) :
    additiveSheafTopSectionValue m u = exteriorOpenModuleTopValue j s a t u :=
  (ConcreteCategory.congr_hom (congrArg (fun v => v.hom.app (op ⊤)) hm) u).trans
    (exteriorOpenModuleReadout_app_top j s a t u)

#print axioms exteriorOpenModuleReadout_app_top_of_eq

theorem exteriorOpenModuleTopValue_read_of_eq {X Y : Scheme.{0}} (j : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (m : (G Y).obj M ⟶ V)
    (e : V.obj.obj (op ⊤) → U.obj.obj (op ⊤))
    (ht : ∀ w : U.obj.obj (op ⊤), e (t.hom.app (op ⊤) w) = w)
    (hm : m = exteriorOpenModuleReadout j s a t) (u : Γ(M,⊤)) :
    e (additiveSheafTopSectionValue m u) = a.hom.app (op ⊤) (s.app ⊤ u) :=
  (congrArg e (exteriorOpenModuleReadout_app_top_of_eq j s a t m hm u)).trans
    (exteriorOpenModuleTopValue_read j s a t e ht u)

#print axioms exteriorOpenModuleTopValue_read_of_eq

set_option maxHeartbeats 1000000 in
theorem exteriorOpenModuleTopReadout {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (u : Γ(M, ⊤)) :
    ((G Y).map s ≫ (P j).map a ≫ t).hom.app (op ⊤) u =
      t.hom.app (op ⊤) (a.hom.app (op ⊤) (s.app ⊤ u)) := rfl

#print axioms exteriorOpenModuleTopReadout

theorem exteriorOpenModuleTopReadout_of_eq {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (s : M ⟶ (Scheme.Modules.pushforward j).obj N)
    {U : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat} {V : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat}
    (a : (G X).obj N ⟶ U) (t : (P j).obj U ⟶ V) (m : (G Y).obj M ⟶ V)
    (hm : m = (G Y).map s ≫ (P j).map a ≫ t) (u : Γ(M,⊤)) :
    m.hom.app (op ⊤) u = t.hom.app (op ⊤) (a.hom.app (op ⊤) (s.app ⊤ u)) :=
  (ConcreteCategory.congr_hom (congrArg (fun v => v.hom.app (op ⊤)) hm) u).trans
    (exteriorOpenModuleTopReadout j s a t u)

#print axioms exteriorOpenModuleTopReadout_of_eq

end

end MumfordUpstream.AlgebraicExteriorModuleSheaf
