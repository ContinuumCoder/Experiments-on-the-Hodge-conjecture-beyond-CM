import MumfordUpstream.ProjectiveOddPrimitiveTate
import MumfordUpstream.PrimitiveFourfoldBettiSign
import MumfordUpstream.PurePrimitiveSignatureTransport
import MumfordUpstream.ProjectiveNormalizedCupTransport

/-! The odd Tate condition can be transported by topology preserving the ample class. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

private abbrev middle (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

private abbrev oddExtension (W : Variety) {U : CS} (u : U ⟶ W.toOver) [IsOpenImmersion u.left]
    (d : W.toOver ⟶ W.toOver) : openInteriorSubspace W u →ₗ[ℚ] W.rationalCohomology 4 :=
  (rationalOddPart (schemeBettiMap Q 4 d).hom).comp (openInteriorSubspace W u).subtype

private abbrev FibPrimitiveCup (W : Variety) := rationalLefschetzCup W (fubiniStudyClassQ W) 4

/-- Comparison on actual rational cohomology is enough to transfer
the odd Tate result between rationally connected compact models.
The comparison identifies primitive cup, odd support, and the normalized
middle form. No comparison of Hodge filtrations is required. -/
theorem projectiveOddRestrictionTate_transfer_of_normalized
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (X Y : Variety)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hRCX : RationallyConnected X) (hRCY : RationallyConnected Y)
    {U V : CS} (u : U ⟶ X.toOver) (v : V ⟶ Y.toOver)
    [Nonempty U.left] [Nonempty V.left] [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (d : X.toOver ⟶ X.toOver) (f : Y.toOver ⟶ Y.toOver)
    (hd : d ≫ d = 𝟙 X.toOver) (hf : f ≫ f = 𝟙 Y.toOver)
    (e : X.rationalCohomology 4 ≃ₗ[ℚ] Y.rationalCohomology 4)
    (l : X.rationalCohomology 6 →ₗ[ℚ] Y.rationalCohomology 6)
    (m : openInteriorSubspace X u →ₗ[ℚ] openInteriorSubspace Y v)
    (hOdd : e.toLinearMap.comp (oddExtension X u d) = (oddExtension Y v f).comp m)
    (hPrimitive : (FibPrimitiveCup Y).comp e.toLinearMap = l.comp (FibPrimitiveCup X))
    (hPair : ∀ x y, normalizedFourfoldMiddlePairing Y hY (e x) (e y) = normalizedFourfoldMiddlePairing X hX x y)
    (hTate : (Y.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 f).hom
      (schemeBettiMap Q 4 v).hom) = ⊤) :
    (X.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤ := by
  obtain ⟨⟨PX⟩,hOffX⟩ := rationallyConnectedFourfoldMiddlePolarization X hX hRCX
  obtain ⟨⟨PY⟩,hOffY⟩ := rationallyConnectedFourfoldMiddlePolarization Y hY hRCY
  obtain ⟨_,hNegX,_⟩ := fubiniStudy_primitiveFourfoldBettiSigns X hX
  obtain ⟨_,_,hPosY⟩ := fubiniStudy_primitiveFourfoldBettiSigns Y hY
  let E := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀
  have hE : E.complexDimension = 1 := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension .E₀
  have hT := rationallyConnected_fourfold_hodgeClasses_one_eq_top E hE X hX hRCX
  let CX := normalizedFourfoldMiddlePairing X hX
  let CY := normalizedFourfoldMiddlePairing Y hY
  have hRaw : pullbackRationalPairing CY e.toLinearMap = (1 : ℚ) • CX := by
    ext x y
    change CY (e x) (e y) = (1 : ℚ) • CX x y
    rw [hPair,one_smul]
  have hNonnegY := projectivePrimitiveInterior_nonnegative_of_oddRestrictionTate loc Y hY v f hf
    (fubiniStudyClassQ Y) PY hOffY CY hPosY hTate
  have hNonnegX := primitiveNonnegative_of_positive_similarity CX CY (oddExtension X u d) (oddExtension Y v f)
    (FibPrimitiveCup X) (FibPrimitiveCup Y) e m l hOdd hPrimitive 1 one_pos hRaw hNonnegY
  apply projectiveOddRestrictionTate_of_primitive_nonnegative loc X hX hRCX u d hd
    (fubiniStudyClassQ X) hT PX hOffX CX ?_ hNonnegX
  intro x hx hn
  exact hNegX x hx ((projectiveFourfold_tateLefschetzCups X hX hT (fubiniStudyClassQ X)).2
    (3,1) (by decide) x hx) hn

theorem projectiveOddRestrictionTate_transfer
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (X Y : Variety)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hRCX : RationallyConnected X) (hRCY : RationallyConnected Y)
    {U V : CS} (u : U ⟶ X.toOver) (v : V ⟶ Y.toOver)
    [Nonempty U.left] [Nonempty V.left] [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (d : X.toOver ⟶ X.toOver) (f : Y.toOver ⟶ Y.toOver)
    (hd : d ≫ d = 𝟙 X.toOver) (hf : f ≫ f = 𝟙 Y.toOver)
    (e : X.rationalCohomology 4 ≃ₗ[ℚ] Y.rationalCohomology 4)
    (l : X.rationalCohomology 6 →ₗ[ℚ] Y.rationalCohomology 6)
    (m : openInteriorSubspace X u →ₗ[ℚ] openInteriorSubspace Y v)
    (hOdd : e.toLinearMap.comp (oddExtension X u d) = (oddExtension Y v f).comp m)
    (hPrimitive : (FibPrimitiveCup Y).comp e.toLinearMap = l.comp (FibPrimitiveCup X))
    (hPair : ∀ x y, middle Y hY (e x) (e y) = middle X hX x y)
    (hDegree : fubiniStudyTopDegreeQ X 3 hX.symm = fubiniStudyTopDegreeQ Y 3 hY.symm)
    (hTate : (Y.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 f).hom
      (schemeBettiMap Q 4 v).hom) = ⊤) :
    (X.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤ := by
  apply projectiveOddRestrictionTate_transfer_of_normalized loc X Y hX hY hRCX hRCY u v d f hd hf e l m hOdd hPrimitive ?_ hTate
  intro x y
  change (fubiniStudyTopDegreeQ Y 3 hY.symm)⁻¹ • middle Y hY (e x) (e y) =
    (fubiniStudyTopDegreeQ X 3 hX.symm)⁻¹ • middle X hX x y
  rw [hPair,hDegree]

#print axioms projectiveOddRestrictionTate_transfer_of_normalized
#print axioms projectiveOddRestrictionTate_transfer

end
end Mumford.Betti
