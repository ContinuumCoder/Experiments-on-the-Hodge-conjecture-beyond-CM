import MumfordUpstream.SmoothProjectiveOpenPaths
import MumfordUpstream.ProjectiveResolutionDimension
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveScheme
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage

/-! The complex points of an integral affine scheme of finite type
are path connected. We use a smooth projective resolution of its closure. -/

namespace MumfordUpstream.IntegralAffineAnalyticPaths

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open SmoothProjectiveOpenPaths ProjectiveResolutionDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem affine_points_nonempty (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsDomain A] : Nonempty (schemeComplexPoints (affineSchemeOver ℂ A)) := by
  let W := affineSchemeOver ℂ A
  let _ : LocallyOfFiniteType W.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ A))
  let _ : JacobsonSpace W.left := LocallyOfFiniteType.jacobsonSpace W.hom
  let _ : IsIntegral W.left := by
    change IsIntegral (Spec (.of A))
    infer_instance
  have hD : Dense (closedPoints W.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨w, hw⟩ := hD.nonempty
  exact ⟨(ComplexPointExistence.complexOverPointsEquivClosedPoints W.hom).symm ⟨w,hw⟩⟩

theorem integralAffine_analyticPathConnected (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsDomain A] : PathConnectedSpace (schemeComplexPoints (affineSchemeOver ℂ A)) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let i : Fin (n + 1) := Fin.last n
  let C := Foundations.Scheme.ProjectiveChartToPolynomial.projectiveChartPolynomial n i
  let u := ProjectiveScheme.projectiveAffineChartOverMap n i
  let e : {j : Fin (n + 1) // j ≠ i} ≃ Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun j : Fin (n + 1) => j = i)]
    simp)
  let ψ : C →ₐ[ℂ] A := φ.comp (MvPolynomial.renameEquiv ℂ e).toAlgHom
  have hψ : Function.Surjective ψ := hφ.comp (MvPolynomial.renameEquiv ℂ e).surjective
  let W := affineSchemeOver ℂ A
  let a : W ⟶ affineSchemeOver ℂ C := affineAlgHomOverSpecEquiv ℂ C A ψ
  let _ : IsClosedImmersion a.left := by
    dsimp only [a]
    rw [affineAlgHomOverSpecEquiv_left]
    exact IsClosedImmersion.spec_of_surjective _ hψ
  let g := a ≫ u
  let _ : IsImmersion g.left := inferInstanceAs (IsImmersion (a.left ≫ u.left))
  let _ : (ProjectiveSpace.projectiveSpace n).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (ProjectiveSpace.projectiveSpaceToBase n)]
    infer_instance
  let _ : CompactSpace W.left := inferInstanceAs (CompactSpace (PrimeSpectrum A))
  let _ : QuasiCompact g.left := by
    change QuasiCompact (show W.left ⟶ ProjectiveSpace.projectiveSpace n from g.left)
    exact quasiCompact_of_compactSpace _
  let _ : IsIntegral W.left := by
    change IsIntegral (Spec (.of A))
    infer_instance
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
  obtain ⟨R, π, hπ, hp, ⟨b, hb⟩, _⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z.left Z.hom P
  let r : R.toOver ⟶ Z := Over.homMk π hπ
  let _ : IsProper r.left := hp
  have hSurj := schemeComplexPoints_map_surjective_of_properPartialIso r b hb
  let V := j.left.opensRange
  let T := schemeAnalyticOpen Z V
  let E : schemeComplexPoints W ≃ₜ T := schemeComplexPoints.openImmersionPointHomeomorph j
  let U := schemeAnalyticOpen R.toOver (r.left ⁻¹ᵁ V)
  have hMem (x : U) : schemeComplexPoints.map r x.val ∈ T := by
    exact x.property
  let F : U → T := fun x => ⟨schemeComplexPoints.map r x.val, hMem x⟩
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := hSurj y.val
    have hxU : x ∈ U := show schemeComplexPoints.map r x ∈ T from hx.symm ▸ y.property
    exact ⟨⟨x,hxU⟩, Subtype.ext hx⟩
  obtain ⟨w⟩ := affine_points_nonempty A
  obtain ⟨x, _⟩ := hF (E w)
  let _ : PathConnectedSpace U := smoothProjectiveAnalyticOpen_pathConnected R _ ⟨x⟩
  have hCont : Continuous F :=
    ((schemeComplexPointsFunctor.map r).hom.continuous.comp continuous_subtype_val).subtype_mk hMem
  let _ : PathConnectedSpace T := hF.pathConnectedSpace hCont
  exact E.symm.surjective.pathConnectedSpace E.symm.continuous

#print axioms integralAffine_analyticPathConnected

end

end MumfordUpstream.IntegralAffineAnalyticPaths
