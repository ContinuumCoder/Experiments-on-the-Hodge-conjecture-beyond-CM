import MumfordUpstream.RationalCurveFromParameterOpen
import MumfordUpstream.ProjectiveRationalConnectednessBirational

/-! An interpolating map to an affine chart restricts to its common
open with another proper model, keeping both marked points. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev P := compactPeriodParameterLine

theorem exists_markedRationalCurve_through_commonOpen {V A B Y : CS}
    (j : V ⟶ P) [IsOpenImmersion j.left] (m : V ⟶ A)
    (i : B ⟶ A) [IsOpenImmersion i.left] (k : B ⟶ Y) [IsProper Y.hom]
    (x y : schemeComplexPoints V) (x' y' : schemeComplexPoints B) (a b : ℂ)
    (ha : x ≫ j = finiteParameterPoint a) (hb : y ≫ j = finiteParameterPoint b)
    (hx : x ≫ m = x' ≫ i) (hy : y ≫ m = y' ≫ i) :
    ∃ f : P ⟶ Y, finiteParameterPoint 0 ≫ f = x' ≫ k ∧
      reciprocalParameterPoint 0 ≫ f = y' ≫ k := by
  let G := m.left ⁻¹ᵁ i.left.opensRange
  let d := openSchemeInclusion V G
  let h := IsOpenImmersion.lift i.left (G.ι ≫ m.left) (by
    rintro _ ⟨z,rfl⟩
    exact z.property)
  have hh : h ≫ i.left = G.ι ≫ m.left := IsOpenImmersion.lift_fac _ _ _
  let l : openSchemeOver V G ⟶ B := Over.homMk h (by
    change h ≫ B.hom = G.ι ≫ V.hom
    rw [← i.w, ← Category.assoc, hh, Category.assoc, m.w])
  have hl : l ≫ i = d ≫ m := Over.OverMorphism.ext hh
  have hLift (v : schemeComplexPoints V) (v' : schemeComplexPoints B) (hv : v ≫ m = v' ≫ i) :
      ∃ w : schemeComplexPoints (openSchemeOver V G), w ≫ d = v ∧ w ≫ l = v' := by
    have hMem : v.underlying ∈ G := by
      change schemeComplexPoints.underlying (v ≫ m) ∈ range i.left
      rw [hv]
      exact ⟨v'.underlying,rfl⟩
    let E := openSchemePointHomeomorph V G
    let w := E.symm ⟨v,hMem⟩
    have hw : w ≫ d = v := by
      change schemeComplexPoints.map (openSchemeInclusion V G) w = _
      rw [← openSchemePointHomeomorph_val]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨v,hMem⟩)
    refine ⟨w,hw,?_⟩
    apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i).injective
    change w ≫ l ≫ i = v' ≫ i
    rw [hl,← Category.assoc,hw,hv]
  obtain ⟨u,hu,hul⟩ := hLift x x' hx
  obtain ⟨v,hv,hvl⟩ := hLift y y' hy
  have h₀ : u ≫ d ≫ j = finiteParameterPoint a := by rw [← Category.assoc,hu,ha]
  have h₁ : v ≫ d ≫ j = finiteParameterPoint b := by rw [← Category.assoc,hv,hb]
  let : IsOpenImmersion (d ≫ j).left := inferInstanceAs (IsOpenImmersion (d.left ≫ j.left))
  obtain ⟨f,hf₀,hf₁⟩ := exists_markedRationalCurve_of_parameterOpen (d ≫ j) (l ≫ k) u v a b h₀ h₁
  rw [← Category.assoc,hul] at hf₀
  rw [← Category.assoc,hvl] at hf₁
  exact ⟨f,hf₀,hf₁⟩

#print axioms exists_markedRationalCurve_through_commonOpen

end
end Mumford.Betti
