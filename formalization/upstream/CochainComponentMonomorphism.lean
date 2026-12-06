import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Colimits

/-! Termwise monomorphisms are preserved by cochain extension and
by the ordinary pushforward of additive sheaves. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem extendMap_termwise_mono {A ι κ : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
    {c : ComplexShape ι} {c' : ComplexShape κ} (e : c.Embedding c')
    {K L : HomologicalComplex A c} (u : K ⟶ L) [∀ n, Mono (u.f n)] (k : κ) :
    Mono ((extendMap u e).f k) := by
  by_cases hk : ∃ n, e.f n = k
  · obtain ⟨n,hn⟩ := hk
    rw [extendMap_f u e hn]
    infer_instance
  · exact (K.isZero_extend_X e k (fun n hn => hk ⟨n,hn⟩)).mono _

theorem additiveSheafPushforward_mono {X Y : TopCat.{0}} (f : X ⟶ Y)
    {M N : X.Sheaf AddCommGrpCat.{0}} (u : M ⟶ N) [Mono u] :
    Mono ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map u) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
  let : P.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).isRightAdjoint
  exact Functor.map_mono P u

#print axioms extendMap_termwise_mono
#print axioms additiveSheafPushforward_mono

end
end MumfordUpstream
