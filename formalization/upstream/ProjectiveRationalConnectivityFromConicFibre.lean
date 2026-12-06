import MumfordUpstream.SpecializedConicCharacterCurve
import MumfordUpstream.ComplexPointDominantOpen

/-! A dominant marked conic fibre supplies rational curves on any
proper model sharing an open with its affine target. -/

namespace Mumford.Betti

open Mumford Mumford.QuadraticCover
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem rationallyConnected_of_dominantSpecializedConic {ι : Type}
    (a b c : MvPolynomial ι ℂ) (m : MvPolynomial (Option ι) ℂ) (i₀ : ι) (s : ℂ)
    {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] (Y : Variety)
    (f : affineSchemeOver ℂ (SpecializedConicRing a b c m i₀ s) ⟶ affineSchemeOver ℂ B)
    [IsDominant f.left] [LocallyOfFinitePresentation f.left] [QuasiCompact f.left]
    (hSmooth : ∀ χ : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[ℂ] ℂ,
      let z := affineConicParameters χ
      (MvPolynomial.eval z b)^2 - 4 * MvPolynomial.eval z a * MvPolynomial.eval z c ≠ 0)
    (hCommon : CommonNonemptyOpen Y.toOver (affineSchemeOver ℂ B)) : RationallyConnected Y := by
  let Z := affineSchemeOver ℂ B
  let T := SpecializedConicRing a b c m i₀ s
  let : IsIntegral Z.left := inferInstanceAs (IsIntegral (Spec (.of B)))
  let : CompactSpace Z.left := inferInstanceAs (CompactSpace (Spec (.of B)))
  let : QuasiSeparatedSpace Z.left := inferInstanceAs (QuasiSeparatedSpace (Spec (.of B)))
  let : IsProper Y.toOver.hom := Y.presentation.isProper
  obtain ⟨U,hU,i,j,hi,hj⟩ := hCommon
  let : IsOpenImmersion i.left := hi
  let : IsOpenImmersion j.left := hj
  obtain ⟨V,hV,hImage⟩ := exists_open_of_dominant_surjectiveOnComplexPoints f
  let D := j.left ⁻¹ᵁ V
  let O : Y.toOver.left.Opens := ⟨i.left '' (D : Set U.left), i.left.isOpenEmbedding.isOpenMap _ D.isOpen⟩
  have hO : O ≠ ⊥ := by
    have hI : IsPreirreducible (univ : Set Z.left) := PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x,_,hx,hxV⟩ := hI (range j.left) V j.left.isOpenEmbedding.isOpen_range V.isOpen
      (by obtain ⟨u⟩ := hU; exact ⟨j.left u,mem_univ _,mem_range_self u⟩)
      (by obtain ⟨v,hv⟩ := (V.ne_bot_iff_nonempty.mp hV); exact ⟨v,mem_univ _,hv⟩)
    obtain ⟨u,rfl⟩ := hx
    have hu : i.left u ∈ O := ⟨u,hxV,rfl⟩
    intro hBot
    rw [hBot] at hu
    exact hu
  have hLift (y : schemeComplexPoints Y.toOver) (hy : y.underlying ∈ O) :
      ∃ (u : schemeComplexPoints U) (χ : T →ₐ[ℂ] ℂ),
        u ≫ i = y ∧ affineSchemePointEquiv T χ ≫ f = u ≫ j := by
    obtain ⟨z,hz,hzy⟩ : y.underlying ∈ i.left '' (D : Set U.left) := hy
    obtain ⟨u,hu⟩ : y ∈ range (schemeComplexPoints.map i) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion i]
      exact ⟨z,hzy⟩
    have he : u.underlying = z := i.left.isOpenEmbedding.injective
      ((congrArg schemeComplexPoints.underlying hu).trans hzy.symm)
    have hMem : schemeComplexPoints.underlying (u ≫ j) ∈ V := by
      change j.left u.underlying ∈ V
      rwa [he]
    obtain ⟨v,hv⟩ := hImage (u ≫ j) hMem
    obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv T).surjective v
    exact ⟨u,χ,hu,hv⟩
  refine ⟨O,hO,fun x y hx hy => ?_⟩
  obtain ⟨x',χ,hx',hχ⟩ := hLift x hx
  obtain ⟨y',ψ,hy',hψ⟩ := hLift y hy
  obtain ⟨V',e,he,g,u,v,hu,hv,hug,hvg⟩ :=
    exists_affineCurve_in_specializedConic a b c m i₀ s χ ψ hSmooth
  let : IsOpenImmersion e.left := he
  have hFirst : u ≫ g ≫ f = x' ≫ j := by rw [← Category.assoc,hug,hχ]
  have hSecond : v ≫ g ≫ f = y' ≫ j := by rw [← Category.assoc,hvg,hψ]
  obtain ⟨F,hF₀,hF₁⟩ :=
    exists_markedRationalCurve_through_commonOpen e (g ≫ f) j i u v x' y' 0 1 hu hv hFirst hSecond
  exact ⟨F,hF₀.trans hx',hF₁.trans hy'⟩

#print axioms rationallyConnected_of_dominantSpecializedConic

end
end Mumford.Betti
