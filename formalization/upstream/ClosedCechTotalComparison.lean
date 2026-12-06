import MumfordUpstream.ReflectHorizontalEdgeQuasiIso
import MumfordUpstream.SmallSheafCoproducts
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionFromQuasiIso

/-! A columnwise resolution of the closed Čech complex gives a total
resolution with the specified degree-zero augmentation. The exact forgetful
comparison follows the same construction as for the Godement resolution. -/

namespace Mumford.ClosedCechTotalComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Cech.UpNatHorizontalEdge.HomologicalComplex₂

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {X : TopCat.{0}}

private abbrev S := X.Sheaf (ModuleCat.{0} ℂ)
private abbrev c := ComplexShape.up ℕ

local instance : HasCoproducts.{0} AddCommGrpCat.{0} :=
  Mumford.SmallSheafCoproducts.abelianGroups

local instance {Y : TopCat.{0}} : HasCoproducts.{0} (Y.Sheaf AddCommGrpCat.{0}) :=
  Mumford.SmallSheafCoproducts.abelian Y

local instance {Y : TopCat.{0}} : HasCoproducts.{0} (S (X := Y)) :=
  Mumford.SmallSheafCoproducts.complex Y

local instance : CategoryWithHomology (S (X := X)) :=
  inferInstanceAs (CategoryWithHomology (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)))

private theorem horizontalEdgeQuasiIso :
    Mumford.ReflectHorizontalEdgeQuasiIso.HorizontalEdgeQuasiIso (S (X := X)) := by
  let F := Complex.SheafForget.Flasque.sheafForget X
  let : F.Additive := Complex.SheafForget.Flasque.sheafForgetAdditive X
  let : F.PreservesHomology := Complex.SheafForget.Flasque.sheafForgetPreservesHomology X
  let : F.ReflectsIsomorphisms := by
    change (sheafCompose (Opens.grothendieckTopology X)
      Complex.SheafForget.Flasque.scalarForget).ReflectsIsomorphisms
    infer_instance
  apply Mumford.ReflectHorizontalEdgeQuasiIso.reflect F
  intro L K a ha z hExact hMono hPos
  exact OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.ResolutionTotal.sheafHorizontalEdge_quasiIso
    L K a ha z hExact hMono hPos

variable (B : HomologicalComplex₂ (S (X := X)) c c) (A : CochainComplex (S (X := X)) ℕ)
  (e : ∀ p, A.X p ⟶ (B.X p).X 0)
  (he : ∀ p q, c.Rel p q → e p ≫ (B.d p q).f 0 = A.d p q ≫ e q)
  (w : ∀ p, e p ≫ (B.X p).d 0 1 = 0)

abbrev edge := totalUpNatHorizontalEdge B A e he w

theorem edge_quasiIso (haug : ∀ p, (ShortComplex.mk (e p) ((B.X p).d 0 1) (w p)).Exact)
    (hmono : ∀ p, Mono (e p)) (hrows : ∀ p q, (B.X p).ExactAt (q + 1)) :
    QuasiIso (edge B A e he w) :=
  horizontalEdgeQuasiIso B A e he w haug hmono hrows

#print axioms edge_quasiIso

end
end Mumford.ClosedCechTotalComparison
