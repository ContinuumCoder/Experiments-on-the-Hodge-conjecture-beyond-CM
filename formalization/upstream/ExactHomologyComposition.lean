import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! The canonical homology comparisons compose for exact functors. -/

namespace MumfordUpstream.ExactHomologyComposition

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]

theorem homologyπ_mapHomologyIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.homologyData.left
  have hπ : S.homologyπ = h.cyclesIso.hom ≫ h.π :=
    h.leftHomologyπ_comp_leftHomologyIso_hom
  rw [h.mapCyclesIso_eq F, hπ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc]
  exact (h.map F).homologyπ_comp_homologyIso_hom

theorem mapHomologyIso_comp (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  have hc : (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
    have : Mono (F.map S.iCycles) := inferInstance
    have : Mono (G.map (F.map S.iCycles)) := inferInstance
    apply (cancel_mono (G.map (F.map S.iCycles))).mp
    have h₁ := ShortComplex.mapCyclesIso_hom_iCycles S (F ⋙ G)
    change (S.mapCyclesIso (F ⋙ G)).hom ≫ G.map (F.map S.iCycles) = _ at h₁
    rw [h₁, Category.assoc]
    change _ = ((S.map F).mapCyclesIso G).hom ≫
      G.map (S.mapCyclesIso F).hom ≫ G.map (F.map S.iCycles)
    rw [← G.map_comp, ShortComplex.mapCyclesIso_hom_iCycles,
      ShortComplex.mapCyclesIso_hom_iCycles]
    rfl
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).mp
  rw [homologyπ_mapHomologyIso, hc]
  change (_ ≫ _) ≫ G.map (F.map S.homologyπ) =
    (S.map F |>.map G).homologyπ ≫ ((S.map F).mapHomologyIso G).hom ≫
      G.map (S.mapHomologyIso F).hom
  rw [← Category.assoc _ ((S.map F).mapHomologyIso G).hom, homologyπ_mapHomologyIso,
    Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, homologyπ_mapHomologyIso]

#print axioms mapHomologyIso_comp

end
end MumfordUpstream.ExactHomologyComposition
