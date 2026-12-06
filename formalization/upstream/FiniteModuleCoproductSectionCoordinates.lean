import MumfordUpstream.CubicProjectiveFreeSections

/-! The coordinates of sections of a finite module coproduct
commute with restriction to smaller ambient opens. -/

namespace MumfordUpstream.CubicProjectiveFreeSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance finiteModuleCoproductBiproducts (X : Scheme.{0}) : HasFiniteBiproducts X.Modules :=
  Abelian.hasFiniteBiproducts

variable {X : Scheme.{0}} {I : Type} [Fintype I] (M : I → X.Modules)

def finiteModuleCoproductSectionsEquiv (U : X.Opens) :
    Γ(∐ M,U) ≃ₗ[Γ(X,U)] (∀ i, Γ(M i,U)) :=
  (AdditiveCoproductSections.additiveCoproductIsoPi (sectionEvaluation X U) M).toLinearEquiv

theorem finiteModuleCoproductSectionsEquiv_restrict {V W : X.Opens} (h : V ≤ W)
    (x : Γ(∐ M,W)) (i : I) :
    finiteModuleCoproductSectionsEquiv M V ((∐ M).val.map (homOfLE h).op x) i =
      (M i).val.map (homOfLE h).op (finiteModuleCoproductSectionsEquiv M W x i) := by
  let p := CoproductMatrixComponents.finiteCoproductProjection M i
  have hV := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation X V) M
    ((∐ M).val.map (homOfLE h).op x) i
  have hW := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation X W) M x i
  change _ = (p.val.app (op V)) ((∐ M).val.map (homOfLE h).op x) at hV
  change _ = (p.val.app (op W)) x at hW
  exact hV.trans ((PresheafOfModules.naturality_apply p.val (homOfLE h).op x).trans
    (congrArg ((M i).val.map (homOfLE h).op) hW.symm))

#print axioms finiteModuleCoproductSectionsEquiv_restrict

end
end MumfordUpstream.CubicProjectiveFreeSections
