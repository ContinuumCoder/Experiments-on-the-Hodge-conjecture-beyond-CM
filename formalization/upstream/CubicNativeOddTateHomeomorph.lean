import MumfordUpstream.CubicNativeOddTateFromCompact
import MumfordUpstream.ProjectiveOddTateHomeomorph

/-! Transferring the native odd intersection Hodge type between marked compact cubic models. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top (X : Variety) := schemePointSpace X.toOver
private abbrev pull {X Y : Variety} (g : top Y ≅ top X) (n : ℕ) :
    X.rationalCohomology n ≃ₗ[ℚ] Y.rationalCohomology n :=
  ((Functor.singularCohomologyFunctor Q n).mapIso g.op).toLinearEquiv

/-- A marked homeomorphism that matches the deck involutions in degree four
and preserves the rational ample class transports odd intersection Tate type. -/
theorem cubicNativeOddTate_of_markedHomeomorph
    (q₁ q₂ : CubicPlaneParameter)
    (j₁ : cubicProjectiveJacobianLocus (coefficients q₁.rows q₁.2) = range (movingSectionAmbientPoint q₁.rows q₁.2))
    (j₂ : cubicProjectiveJacobianLocus (coefficients q₂.rows q₂.2) = range (movingSectionAmbientPoint q₂.rows q₂.2))
    (X Y : Variety) (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hrX : RationallyConnected X) (hrY : RationallyConnected Y)
    (u : movingCubicRegularOver q₁ j₁ ⟶ X.toOver) (v : movingCubicRegularOver q₂ j₂ ⟶ Y.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    [Nonempty (movingCubicRegularOver q₁ j₁).left] [Nonempty (movingCubicRegularOver q₂ j₂).left]
    [IsIntegral (movingCubicRegularOver q₂ j₂).left]
    (s : X.toOver ⟶ X.toOver) (t : Y.toOver ⟶ Y.toOver)
    (hs : s ≫ s = 𝟙 _) (ht : t ≫ t = 𝟙 _)
    (hSu : u ≫ s = movingCubicRegularAlgebraicSign q₁ j₁ ≫ u)
    (hTv : v ≫ t = movingCubicRegularAlgebraicSign q₂ j₂ ≫ v)
    (g : top Y ≅ top X)
    (b : schemePointSpace (movingCubicRegularOver q₂ j₂) ≅ schemePointSpace (movingCubicRegularOver q₁ j₁))
    (hMark : b.hom ≫ schemeComplexPointsFunctor.map u = schemeComplexPointsFunctor.map v ≫ g.hom)
    (hAmple : pull g 2 (fubiniStudyClassQ X) = fubiniStudyClassQ Y)
    (hDeck : ∀ x, pull g 4 ((schemeBettiMap Q 4 s).hom x) = (schemeBettiMap Q 4 t).hom (pull g 4 x))
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (hType : CubicNativeOddTate q₂) : CubicNativeOddTate q₁ := by
  obtain ⟨⟨PX⟩,_⟩ := rationallyConnectedFourfoldMiddlePolarization X hX hrX
  obtain ⟨⟨PY⟩,hOff⟩ := rationallyConnectedFourfoldMiddlePolarization Y hY hrY
  have hYtate := cubicRegularOddRestrictionTate_of_nativeInterior q₂ j₂ Y hY v t ht hTv loc
    (fun _ hG x hx => cubicNativeOddTate_of_realization q₂ j₂ loc hType Y hY v hG x hx) PY hOff
  have hXTate := projectiveOddRestrictionTate_of_homeomorph loc X Y hX hY hrX hrY u v s t hs ht g
    hAmple (markedHomeomorph_restriction_zero_iff u v g b hMark) hDeck hYtate
  exact cubicNativeOddTate_of_compactOddRestriction q₁ j₁ X hX u s hSu loc PX hXTate

/-- A marked homeomorphism preserving the rational polarization and
the deck map identifies the Tate property in both fibres. -/
theorem cubicNativeOddTate_iff_of_markedHomeomorph
    (q₁ q₂ : CubicPlaneParameter)
    (j₁ : cubicProjectiveJacobianLocus (coefficients q₁.rows q₁.2) = range (movingSectionAmbientPoint q₁.rows q₁.2))
    (j₂ : cubicProjectiveJacobianLocus (coefficients q₂.rows q₂.2) = range (movingSectionAmbientPoint q₂.rows q₂.2))
    (X Y : Variety) (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hrX : RationallyConnected X) (hrY : RationallyConnected Y)
    (u : movingCubicRegularOver q₁ j₁ ⟶ X.toOver) (v : movingCubicRegularOver q₂ j₂ ⟶ Y.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    [Nonempty (movingCubicRegularOver q₁ j₁).left] [Nonempty (movingCubicRegularOver q₂ j₂).left]
    [IsIntegral (movingCubicRegularOver q₁ j₁).left] [IsIntegral (movingCubicRegularOver q₂ j₂).left]
    (s : X.toOver ⟶ X.toOver) (t : Y.toOver ⟶ Y.toOver)
    (hs : s ≫ s = 𝟙 _) (ht : t ≫ t = 𝟙 _)
    (hSu : u ≫ s = movingCubicRegularAlgebraicSign q₁ j₁ ≫ u)
    (hTv : v ≫ t = movingCubicRegularAlgebraicSign q₂ j₂ ≫ v)
    (g : top Y ≅ top X)
    (b : schemePointSpace (movingCubicRegularOver q₂ j₂) ≅ schemePointSpace (movingCubicRegularOver q₁ j₁))
    (hMark : b.hom ≫ schemeComplexPointsFunctor.map u = schemeComplexPointsFunctor.map v ≫ g.hom)
    (hAmple : pull g 2 (fubiniStudyClassQ X) = fubiniStudyClassQ Y)
    (hDeck : ∀ x, pull g 4 ((schemeBettiMap Q 4 s).hom x) = (schemeBettiMap Q 4 t).hom (pull g 4 x))
    (loc : ProjectiveBoundaryLocalizationDegreeFive) :
    CubicNativeOddTate q₁ ↔ CubicNativeOddTate q₂ := by
  have hInv (n : ℕ) : pull g.symm n = (pull g n).symm := rfl
  have hB : b.inv ≫ schemeComplexPointsFunctor.map v = schemeComplexPointsFunctor.map u ≫ g.inv := by
    apply (cancel_epi b.hom).mp
    rw [b.hom_inv_id_assoc, ← Category.assoc, hMark,Category.assoc,g.hom_inv_id,Category.comp_id]
  have hA : pull g.symm 2 (fubiniStudyClassQ Y) = fubiniStudyClassQ X := by
    rw [hInv,← hAmple,LinearEquiv.symm_apply_apply]
  have hD (y : Y.rationalCohomology 4) :
      pull g.symm 4 ((schemeBettiMap Q 4 t).hom y) = (schemeBettiMap Q 4 s).hom (pull g.symm 4 y) := by
    rw [hInv]
    apply (pull g 4).injective
    rw [LinearEquiv.apply_symm_apply,hDeck,LinearEquiv.apply_symm_apply]
  exact ⟨cubicNativeOddTate_of_markedHomeomorph q₂ q₁ j₂ j₁ Y X hY hX hrY hrX v u t s ht hs
    hTv hSu g.symm b.symm hB hA hD loc,
      cubicNativeOddTate_of_markedHomeomorph q₁ q₂ j₁ j₂ X Y hX hY hrX hrY u v s t hs ht
        hSu hTv g b hMark hAmple hDeck loc⟩

#print axioms cubicNativeOddTate_of_markedHomeomorph
#print axioms cubicNativeOddTate_iff_of_markedHomeomorph

end
end MumfordUpstream.CubicAmbientTopology
