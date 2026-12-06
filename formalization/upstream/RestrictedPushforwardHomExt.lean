import MumfordUpstream.CochainOpenFactorization
import MumfordUpstream.ComplexSheafPushforwardComparison

/-! Restriction to an actual open detects equality after an insertion
that is an isomorphism on that open. -/

namespace MumfordUpstream.DerivedRestrictionAdjunction

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSheafPushforwardComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {G : C ⥤ D} {P : D ⥤ C} {S : E ⥤ D} (adj : G ⊣ P)

include adj in
theorem HomToRestrictedPushforward_ext {A B : C} {T : D} (m : A ⟶ B) [Epi (G.map m)]
    {u v : B ⟶ P.obj T} (h : m ≫ u = m ≫ v) : u = v := by
  exact (adj.homEquiv B T).symm.injective <| (cancel_epi (G.map m)).mp
    ((adj.homEquiv_naturality_left_symm m u).symm.trans
      ((congrArg (adj.homEquiv A T).symm h).trans (adj.homEquiv_naturality_left_symm m v)))

include adj in
theorem HomToCompositeRestrictedPushforward_ext {Q : E ⥤ C} (iso : S ⋙ P ≅ Q)
    {A B : C} {T : E} (m : A ⟶ B) [Epi (G.map m)]
    {u v : B ⟶ Q.obj T} (h : m ≫ u = m ≫ v) : u = v := by
  apply (cancel_mono (iso.inv.app T)).mp
  exact HomToRestrictedPushforward_ext adj m
    ((Category.assoc m u (iso.inv.app T)).symm.trans
      ((congrArg (· ≫ iso.inv.app T) h).trans (Category.assoc m v (iso.inv.app T))))

theorem pullbackCochainComponent_isIso {C' D' : Type*} [Category C'] [Category D']
    [Abelian C'] [Abelian D'] (G' : C' ⥤ D') [G'.Additive]
    {K L : CochainComplex.Plus C'} (m : K ⟶ L)
    [IsIso (G'.mapCochainComplexPlus.map m)] (q : ℤ) :
    IsIso (G'.map (m.hom.f q)) := by
  let E := CochainComplex.Plus.ι D' ⋙ HomologicalComplex.eval D' (.up ℤ) q
  exact E.map_isIso (G'.mapCochainComplexPlus.map m)

#print axioms HomToCompositeRestrictedPushforward_ext
#print axioms pullbackCochainComponent_isIso

end
end MumfordUpstream.DerivedRestrictionAdjunction

