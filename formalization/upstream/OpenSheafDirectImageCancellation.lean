import MumfordUpstream.OpenCochainDirectImageExtension
import MumfordUpstream.TopologicalCochainPushforward

/-! Once a coefficient restriction is invertible on an open, it
determines maps into any direct image through that open. -/

namespace MumfordUpstream.OpenCochainDirectImageExtension

open CategoryTheory TopologicalSpace
open MumfordUpstream.TopologicalCochainPushforward

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf Ab X
private abbrev R {X : TopCat.{0}} (W : Opens X) := W.isOpenEmbedding.sheafPullback Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f

theorem sheafToOpenDirectImage_ext {X S : TopCat.{0}} (W : Opens X)
    (g : S ⟶ (Opens.toTopCat X).obj W)
    {A B : Sh X} (r : A ⟶ B) (hr : IsIso ((R W).map r))
    {C : Sh S} (m₁ m₂ : B ⟶ (P (g ≫ W.inclusion')).obj C)
    (h : r ≫ m₁ = r ≫ m₂) : m₁ = m₂ := by
  letI := hr
  let e := (additivePushforwardComposition g W.inclusion').app C
  let a := openSheafDirectAdjunction W
  apply (cancel_mono e.inv).mp
  apply (a.homEquiv B ((P g).obj C)).symm.injective
  apply (cancel_epi ((R W).map r)).mp
  rw [← a.homEquiv_naturality_left_symm, ← a.homEquiv_naturality_left_symm]
  exact congrArg (a.homEquiv A ((P g).obj C)).symm
    (by rw [← Category.assoc, ← Category.assoc, h])

#print axioms sheafToOpenDirectImage_ext

end
end MumfordUpstream.OpenCochainDirectImageExtension
