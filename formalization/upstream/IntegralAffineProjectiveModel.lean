import MumfordUpstream.CommonNonemptyOpenComposition
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveScheme
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage

/-! A finite-type integral affine complex scheme has a common
nonempty open with a smooth projective variety. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem exists_projectiveModel_of_integralAffine (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsDomain A] :
    ∃ V : IntegralProjectiveVariety, CommonNonemptyOpen V.toOver (affineSchemeOver ℂ A) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let i : Fin (n + 1) := Fin.last n
  let C := Foundations.Scheme.ProjectiveChartToPolynomial.projectiveChartPolynomial n i
  let u := ProjectiveScheme.projectiveAffineChartOverMap n i
  let e : {j : Fin (n + 1) // j ≠ i} ≃ Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun j : Fin (n + 1) => j = i)]
    simp)
  let ψ : C →ₐ[ℂ] A := φ.comp (MvPolynomial.renameEquiv ℂ e).toAlgHom
  let W := affineSchemeOver ℂ A
  let a : W ⟶ affineSchemeOver ℂ C := affineAlgHomOverSpecEquiv ℂ C A ψ
  let _ : IsClosedImmersion a.left := by
    dsimp only [a]
    rw [affineAlgHomOverSpecEquiv_left]
    exact IsClosedImmersion.spec_of_surjective _ (hφ.comp (MvPolynomial.renameEquiv ℂ e).surjective)
  let g := a ≫ u
  let _ : IsImmersion g.left := inferInstanceAs (IsImmersion (a.left ≫ u.left))
  let _ : (ProjectiveSpace.projectiveSpace n).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (ProjectiveSpace.projectiveSpaceToBase n)]
    infer_instance
  let _ : CompactSpace W.left := inferInstanceAs (CompactSpace (PrimeSpectrum A))
  let _ : QuasiCompact g.left := by
    change QuasiCompact (show W.left ⟶ ProjectiveSpace.projectiveSpace n from g.left)
    exact quasiCompact_of_compactSpace _
  let _ : IsIntegral W.left := inferInstanceAs (IsIntegral (Spec (.of A)))
  let _ : IsIntegral g.left.image :=
    Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral g.left
  let Z := Over.mk (g.left.imageι ≫ ProjectiveSpace.projectiveSpaceToBase n)
  let _ : IsIntegral Z.left := inferInstanceAs (IsIntegral g.left.image)
  let j : W ⟶ Z := Over.homMk g.left.toImage (by
    change g.left.toImage ≫ g.left.imageι ≫ ProjectiveSpace.projectiveSpaceToBase n = W.hom
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact g.w)
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion g.left.toImage)
  let P : ProjectivePresentation Z.left Z.hom := ⟨n, g.left.imageι, inferInstance, rfl⟩
  obtain ⟨R, π, hπ, _, ⟨b, hb⟩, _⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z.left Z.hom P
  let D := Over.mk (b.source.ι ≫ R.toOver.hom)
  let k : D ⟶ R.toOver := Over.homMk b.source.ι rfl
  let q : D ⟶ Z := Over.homMk (b.iso.hom ≫ b.target.ι) (by
    change (b.iso.hom ≫ b.target.ι) ≫ Z.hom = b.source.ι ≫ R.toOver.hom
    rw [← hb, Category.assoc, hπ] <;> rfl)
  have hD : Nonempty D.left := by
    obtain ⟨x,hx⟩ := b.dense_source.nonempty
    exact ⟨⟨x,hx⟩⟩
  have h₁ : CommonNonemptyOpen R.toOver Z :=
    ⟨D, hD, k, q,
      inferInstanceAs (IsOpenImmersion b.source.ι),
      inferInstanceAs (IsOpenImmersion (b.iso.hom ≫ b.target.ι))⟩
  have h₂ : CommonNonemptyOpen Z W := ⟨W, inferInstance, j, 𝟙 _, inferInstance, inferInstance⟩
  exact ⟨R, h₁.trans h₂⟩

#print axioms exists_projectiveModel_of_integralAffine

end
end Mumford.Betti
