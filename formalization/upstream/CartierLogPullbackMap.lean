import MumfordUpstream.CartierPolePullback
import MumfordUpstream.ConormalPresheafPullback

/-! The canonical pullback of the actual logarithmic sheaf in a
Cartesian square of effective Cartier divisors. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local instance cartierLogPullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance cartierLogPullbackSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable {X Y : Over complexBase} {E E' : Scheme.{0}}
  (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
  [IsClosedImmersion c] [IsClosedImmersion d] (H : IsPullback d g f.left c)
  (hc : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c)
  (hd : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals d)

private abbrev I {X E : Scheme.{0}} (c : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev K {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj
    (kernel (conormalWedgePresheaf Z i q))

/-- Pull back the native conormal kernel and the intrinsic pole
line, then recover the actual logarithmic module. -/
def cartierLogModulePullbackMap (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (hJ : Invertible.Scheme.Modules.IsInvertible (I d)) :
    (Scheme.Modules.pullback f.left).obj (cartierLogModule Y c q hI) ⟶ cartierLogModule X d q hJ := by
  let F := Scheme.Modules.pullback f.left
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f.left
  let P := poleLine Y c
  let P' := poleLine X d
  let a := cartierPoleModulePullbackIso c d f.left g H hc hd
  let T : F.obj (P ⊗ P) ≅ P' ⊗ P' := (Functor.Monoidal.μIso F P P).symm ≪≫ (a ⊗ᵢ a)
  let i := F.mapIso (cartierLogModuleIsoTwistedSheafifiedKernel Y c q hI) ≪≫
    (Functor.Monoidal.μIso F (K c q) (P ⊗ P)).symm
  let j := cartierLogModuleIsoTwistedSheafifiedKernel X d q hJ
  let k := conormalKernelSheafPullback c d f g H.w.symm q
  exact i.hom ≫ (k ⊗ₘ T.hom) ≫ j.inv

/-- The only isomorphism test left in the logarithmic comparison
is that for the canonical map of the conormal kernels. -/
theorem cartierLogModulePullbackMap_isIso_of_conormal (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (hJ : Invertible.Scheme.Modules.IsInvertible (I d))
    (hK : IsIso (conormalKernelSheafPullback c d f g H.w.symm q)) :
    IsIso (cartierLogModulePullbackMap c d f g H hc hd q hI hJ) := by
  unfold cartierLogModulePullbackMap
  infer_instance

#print axioms cartierLogModulePullbackMap
#print axioms cartierLogModulePullbackMap_isIso_of_conormal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
