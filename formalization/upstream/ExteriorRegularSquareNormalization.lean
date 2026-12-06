import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.ExteriorComplementTopSections

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option maxHeartbeats 2200000

theorem exteriorRegularSquareNormalization {X Y : Scheme.{0}} (f : X ⟶ Y)
    {a b : Y ⟶ complexBase} (h : a = b) (q : ℕ) {N : Y.Modules}
    (r : exteriorModuleSheaf (Over.mk a) q ⟶ N)
    (s : N ⟶ (Scheme.Modules.pushforward f).obj (exteriorModuleSheaf (Over.mk (f ≫ a)) q))
    (hr : r ≫ s = exteriorModuleSheafToPushforward (exteriorRestrictionOverMap f a) q)
    (s' : N ⟶ (Scheme.Modules.pushforward f).obj (exteriorModuleSheaf (Over.mk (f ≫ b)) q))
    (hs : s' = modulePushforwardComposite f s (exteriorStructureChange (congrArg (f ≫ ·) h) q))
    (t : exteriorModuleSheaf (Over.mk b) q ⟶
      (Scheme.Modules.pushforward f).obj (exteriorModuleSheaf (Over.mk (f ≫ b)) q))
    (ht : exteriorModuleSheafToPushforward (exteriorRestrictionOverMap f b) q = t) :
    r ≫ s' = exteriorStructureChange h q ≫ t := by
  subst s'
  subst t
  unfold modulePushforwardComposite
  exact exteriorModuleSheafToPushforward_structureChange_of_factor f h q N r s hr

#print axioms exteriorRegularSquareNormalization

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
