import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

/-! The complex points of a pullback square identify its image as a preimage. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

theorem complexPoint_range_eq_preimage_of_pullback
    {U V X Y : CS} (a : U ⟶ V) (u : U ⟶ X) (v : V ⟶ Y) (f : X ⟶ Y)
    (h : IsPullback a.left u.left v.left f.left) :
    range (schemeComplexPoints.map u) =
      schemeComplexPoints.map f ⁻¹' range (schemeComplexPoints.map v) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨schemeComplexPoints.map a t, ?_⟩
    apply Over.OverMorphism.ext
    change (t.left ≫ a.left) ≫ v.left = (t.left ≫ u.left) ≫ f.left
    rw [Category.assoc, h.w, Category.assoc]
  · rintro ⟨y, hy⟩
    have he : y.left ≫ v.left = x.left ≫ f.left := congrArg Over.Hom.left hy
    let l := h.lift y.left x.left he
    let z : schemeComplexPoints U := Over.homMk l (by
      change l ≫ U.hom = _
      rw [← u.w, ← Category.assoc, h.lift_snd]
      exact x.w)
    refine ⟨z, ?_⟩
    apply Over.OverMorphism.ext
    exact h.lift_snd _ _ _

#print axioms complexPoint_range_eq_preimage_of_pullback

end MumfordUpstream.GaussianWeierstrassGraphComparison
