import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mumford.DeligneIntersectionBoundary
import Mumford.SimplyConnectedLocalSheaf

/-! Parallel transport in stalks and its compatibility with local sections. -/

noncomputable section

namespace MumfordUpstream

open CategoryTheory TopologicalSpace Mumford.DeligneIntersectionComplex
open Mumford.SimplyConnectedLocalSheaf

private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

/-- Parallel transport in a local system takes values in its actual
stalks. The identities specify a functor on the fundamental groupoid. -/
structure LocalSystemPathTransport {S : TopCat.{0}} (L : RationalSheaves S) where
  along {s t : S} : Path.Homotopic.Quotient s t → ((ST s).obj L ≃ₗ[ℚ] (ST t).obj L)
  along_refl (s : S) (x : (ST s).obj L) : along (Path.Homotopic.Quotient.refl s) x = x
  along_trans {s t u : S} (a : Path.Homotopic.Quotient s t) (b : Path.Homotopic.Quotient t u)
    (x : (ST s).obj L) : along (a.trans b) x = along b (along a x)

/-- The fully faithful monodromy functor for rational local systems on
a connected, locally simply connected space. The fibre functor in this
statement is the ordinary sheaf stalk. -/
structure StalkMonodromyFullFaithful (S : TopCat.{0}) (s : S) where
  representation (F : RationalSheaves S) : HasLocalGermBasis F →
    FundamentalGroup S s →* ((ST s).obj F ≃ₗ[ℚ] (ST s).obj F)
  intertwines {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L) (f : F ⟶ L) :
    ∀ g x, ((ST s).map f).hom (representation F hF g x) =
      representation L hL g (((ST s).map f).hom x)
  full {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L)
    (a : (ST s).obj F →ₗ[ℚ] (ST s).obj L)
    (ha : ∀ g x, a (representation F hF g x) = representation L hL g (a x)) :
    ∃ f : F ⟶ L, ((ST s).map f).hom = a
  faithful {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L)
    (f g : F ⟶ L) : (ST s).map f = (ST s).map g → f = g

end MumfordUpstream

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open CategoryTheory TopologicalSpace Mumford.DeligneIntersectionComplex

/-- Transport is characterized on the usual trivializing opens by
fixing the germs of each local section along a path in that open. -/
def IsLocalSectionTransport {S : TopCat.{0}} {L : RationalSheaves S}
    (T : LocalSystemPathTransport L) : Prop :=
  ∀ (U : Opens S) (_hU : ∀ (s : S) (hs : s ∈ U), IsIso (TopCat.Presheaf.germ L.obj U s hs))
    (s t : U) (η : Path.Homotopic.Quotient s t) (a : L.obj.obj (Opposite.op U)),
    T.along (Path.Homotopic.Quotient.map η U.inclusion'.hom) (TopCat.Presheaf.germ L.obj U s.val s.property a) =
      TopCat.Presheaf.germ L.obj U t.val t.property a

end MumfordUpstream.CurveProjectiveHilbertFamilies

end
