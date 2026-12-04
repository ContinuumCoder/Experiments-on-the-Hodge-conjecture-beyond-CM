import MumfordUpstream.CubicAlgebraicDivisorOverlap

/-! Restricting the scheme-theoretic image of a quasicompact morphism
to an open computes the image of the restricted morphism. -/

namespace MumfordUpstream.CubicAlgebraicDivisorOverlap

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem schemeImage_openBaseChange {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    [QuasiCompact f] [IsOpenImmersion v] (h : IsPullback g u v f) :
    ∃ l : g.image ⟶ f.image, IsPullback l g.imageι f.imageι v := by
  let j := pullback.snd f.imageι v
  have hj : IsPullback j (pullback.fst f.imageι v) v f.imageι := (IsPullback.of_hasPullback _ _).flip
  have hk : g.ker = j.ker := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g u v h,
      Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f.imageι j (pullback.fst f.imageι v) v hj]
    change _ = (f.ker.subschemeι.ker.ideal _).comap _
    rw [Scheme.IdealSheafData.ker_subschemeι]
  have hk' : g.imageι.ker = j.ker := by
    change g.ker.subschemeι.ker = _
    rw [Scheme.IdealSheafData.ker_subschemeι, hk]
  let e := closedImmersionsIso_of_sameKernel g.imageι j hk'
  have he : e.hom ≫ j = g.imageι := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  refine ⟨e.hom ≫ pullback.fst f.imageι v, IsPullback.of_iso_pullback ⟨?_⟩ e rfl he⟩
  change (e.hom ≫ pullback.fst f.imageι v) ≫ f.imageι = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, he]

#print axioms schemeImage_openBaseChange

end

end MumfordUpstream.CubicAlgebraicDivisorOverlap
