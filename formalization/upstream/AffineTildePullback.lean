import MumfordUpstream.AffineQuasiCoherentSectionMaps
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Pullback along an affine morphism is extension of scalars on
associated module sheaves. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B : CommRingCat.{0}} (φ : A ⟶ B)

/-- Global sections of the scheme pushforward are restricted affine
scalars, naturally in the pushed-forward module sheaf. -/
def pushforwardTopNatIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := A) ≅
      moduleSpecΓFunctor (R := B) ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (pushforwardTopIso φ) (by
    intro M N f
    let e := pushforwardCompModulesSpecToSheafIso φ
    apply ConcreteCategory.hom_ext
    intro x
    have h := congrArg (fun m => m.hom.app (op (⊤ : (Spec A).Opens))) (e.hom.naturality f)
    exact ConcreteCategory.congr_hom h x)

/-- The literal scheme pullback of an associated sheaf is the
associated sheaf of the extension of scalars of its module. -/
def pullbackTildeIso :
    tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor B := by
  let a := (tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
  exact (a.ofNatIsoRight (pushforwardTopNatIso φ)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := B)))

#print axioms pullbackTildeIso

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
