import MumfordUpstream.CubicFibreStrictSupport
import MumfordUpstream.BirationalPushPull
import OAI.AlgebraicGeometry.Cycles.Functoriality.BirationalDegree

/-! Common resolution of two proper models and the degree of its maps.
The existence input is the relative Chow lemma followed by resolution
preserving the indicated smooth open of the graph closure. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

/-- The common marked open is affine and smooth. The graph closure
in the proper product admits projective resolution relative to the open. -/
def ProjectiveCommonMarkedResolution : Prop :=
  ∀ {U V W : CS} (i : U ⟶ V) (j : U ⟶ W)
    (_hU : IsIntegral U.left) (_hAff : IsAffine U.left) (_hSm : Smooth U.hom)
    (_hV : IsIntegral V.left) (_hPV : IsProper V.hom)
    (_hW : IsIntegral W.left) (_hPW : IsProper W.hom)
    (_hi : IsOpenImmersion i.left) (_hj : IsOpenImmersion j.left),
    ∃ (D : Variety) (r : U ⟶ D.toOver) (f : D.toOver ⟶ V) (g : D.toOver ⟶ W),
      IsOpenImmersion r.left ∧ IsProper f.left ∧ IsProper g.left ∧
      IsPullback (𝟙 U.left) r.left i.left f.left ∧ IsPullback (𝟙 U.left) r.left j.left g.left

theorem genericPoint_residueDegree_one_of_commonOpen {U V W : CS} (r : U ⟶ V) (j : U ⟶ W)
    (g : V ⟶ W) [IsIntegral U.left] [IsIntegral V.left] [IsIntegral W.left]
    [IsOpenImmersion r.left] [IsOpenImmersion j.left] (h : r ≫ g = j) :
    g.left (genericPoint V.left) = genericPoint W.left ∧ g.left.residueDegree (genericPoint V.left) = 1 := by
  have hleft := congrArg Over.Hom.left h
  constructor
  · have e := congrArg (fun m : U.left ⟶ W.left => m (genericPoint U.left)) hleft
    change g.left (r.left (genericPoint U.left)) = j.left (genericPoint U.left) at e
    rwa [genericPoint_eq_of_isOpenImmersion r.left, genericPoint_eq_of_isOpenImmersion j.left] at e
  · have e := congrArg (fun m : U.left ⟶ W.left => m.residueDegree (genericPoint U.left)) hleft
    change (r.left ≫ g.left).residueDegree (genericPoint U.left) = j.left.residueDegree (genericPoint U.left) at e
    rw [ResidueDegree.Construction.residueDegree_pre_immersion, genericPoint_eq_of_isOpenImmersion r.left] at e
    exact e.trans (BirationalDegree.Construction.residueDegree_eq_one_of_immersion _ _)

theorem genericPoint_residueDegree_one_of_markedPullback {U V W : CS} (r : U ⟶ V) (j : U ⟶ W)
    (g : V ⟶ W) [IsIntegral U.left] [IsIntegral V.left] [IsIntegral W.left]
    [IsOpenImmersion r.left] [IsOpenImmersion j.left]
    (h : IsPullback (𝟙 U.left) r.left j.left g.left) :
    g.left (genericPoint V.left) = genericPoint W.left ∧ g.left.residueDegree (genericPoint V.left) = 1 := by
  apply genericPoint_residueDegree_one_of_commonOpen r j g
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left,Category.id_comp] using h.w.symm

#print axioms genericPoint_residueDegree_one_of_markedPullback

end
end Mumford.Betti
