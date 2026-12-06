import MumfordUpstream.ModuleOpenMapIso

/-! Forgetting the structure-sheaf action commutes with open restriction. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (U : X.Opens)

theorem sheafPullback_toSheaf_map_isIso {M N : X.Modules} (f : M ⟶ N)
    (h : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) :
    IsIso ((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{0}).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f)) := by
  change IsIso ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map
    ((Scheme.Modules.restrictFunctor U.ι).map f))
  exact (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map_isIso _

#print axioms sheafPullback_toSheaf_map_isIso

end
end MumfordUpstream
