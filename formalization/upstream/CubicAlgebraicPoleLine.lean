import MumfordUpstream.CubicAlgebraicDivisorSection
import MumfordUpstream.CubicProjectiveFreeSectionDetection
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealEquationFrame
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleEvaluation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! # The pole line bundle of a relative cubic hypersurface -/

namespace MumfordUpstream.CubicAlgebraicPoleLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial Opposite
open CubicAlgebraicDivisorCharts CubicAlgebraicDivisorSection CubicRelativeEuler CubicRelativeTwistFrames
open CubicProjectiveFreeSections CubicProjectiveFreeSectionDetection
open CubicProjectiveOpenTensorSections CubicProjectiveTensorUnit
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

variable {B : Type} [CommRing B]

private abbrev P := relativeProjectiveFour B
private abbrev U := relativeChart B
private abbrev T := relativeTwist B 3
private abbrev O := Line.Bundles.structureModule (relativeProjectiveFour B)

abbrev cubicIdealModule (F : homogeneousSubmodule (Fin 5) B 3) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule (cubicChartImmersion F)

abbrev cubicPoleModule (F : homogeneousSubmodule (Fin 5) B 3) :=
  Dual.Scheme.Modules.dualObj (cubicIdealModule F)

variable (F : homogeneousSubmodule (Fin 5) B 3)

private theorem equation_kernel (i : Fin 5) :
    RingHom.ker ((cubicChartImmersion F).app (U (B := B) i)).hom = Ideal.span {cubicChartEquation F i} :=
  (Scheme.Hom.ker_apply (cubicChartImmersion F) (cubicCoordinateOpen B i)).symm.trans (cubicChartImmersion_kernel F i)

private def idealFrame (i : Fin 5) : Γ(cubicIdealModule F, U (B := B) i) :=
  IdealEquationFrame.BundleCycles.schemeIdealEquationSection (cubicChartImmersion F) (U (B := B) i)
    (cubicChartEquation F i) (equation_kernel F i)

set_option backward.isDefEq.respectTransparency false in
private theorem idealFrame_transition (i k : Fin 5) :
    (cubicIdealModule F).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op (idealFrame F i) =
      (show Γ(P (B := B), relativeOverlap B i k) from (coordinateOpenTransitionUnit (R := B) i k).val) ^ 3 •
        (show Γ(cubicIdealModule F, relativeOverlap B i k) from
          (cubicIdealModule F).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op (idealFrame F k)) := by
  let f := cubicChartImmersion F
  let W := relativeOverlap B i k
  let m := Scheme.IdealModule.BundleCycles.schemeIdealModuleSectionLinear f W
  let a := (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op
  let b := (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op
  let u : Γ(P (B := B), W) := (coordinateOpenTransitionUnit (R := B) i k).val
  apply (Scheme.IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective f W)
  have h (j : Fin 5) :
      Scheme.IdealModule.BundleCycles.schemeIdealModuleSectionLinear f (U (B := B) j) (idealFrame F j) =
        cubicChartEquation F j :=
    IdealEquationFrame.BundleCycles.schemeIdealEquationSection_image f (U (B := B) j) (cubicChartEquation F j) (equation_kernel F j)
  rw [m.map_smul, IdealEquationFrame.BundleCycles.schemeIdealModuleSectionLinear_restrict,
    IdealEquationFrame.BundleCycles.schemeIdealModuleSectionLinear_restrict, h, h]
  exact chartEquation_transition F i k

private abbrev idealTensor := cubicIdealModule F ⊗ T (B := B)

private def localUnit (i : Fin 5) : Γ(idealTensor F, U (B := B) i) :=
  TensorSections.tensorSection (cubicIdealModule F) (T (B := B)) (U (B := B) i)
    (idealFrame F i) (relativeTwistFrameSection B i 3)

set_option backward.isDefEq.respectTransparency false in
private theorem localUnit_compatible (i k : Fin 5) :
    (idealTensor F).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := B) i k)).op (localUnit F i) =
      (idealTensor F).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := B) i k)).op (localUnit F k) := by
  let M := cubicIdealModule F
  let T := relativeTwist B 3
  let W := relativeOverlap B i k
  let hi := coordinateOpenOverlap_le_left (R := B) i k
  let hk := coordinateOpenOverlap_le_right (R := B) i k
  let r : Γ(P (B := B), W) := (coordinateOpenTransitionUnit (R := B) i k).val
  let x := M.presheaf.map (homOfLE hi).op (idealFrame F i)
  let y := M.presheaf.map (homOfLE hk).op (idealFrame F k)
  let a := T.presheaf.map (homOfLE hi).op (relativeTwistFrameSection B i 3)
  let b := T.presheaf.map (homOfLE hk).op (relativeTwistFrameSection B k 3)
  let s := TensorSections.tensorSection M T W
  have h₁ : (show Γ(M, W) from x) = r ^ 3 • (show Γ(M, W) from y) := idealFrame_transition F i k
  have h₂ : (show Γ(T, W) from b) = r ^ 3 • (show Γ(T, W) from a) := by
    simpa only [zpow_ofNat, Units.val_pow_eq_pow_val] using relativeTwistFrameSection_transition B i k 3
  calc
    _ = s x a := TensorSections.tensorSection_restrict M T hi _ _
    _ = s (r ^ 3 • (show Γ(M, W) from y)) a := congrArg (s · a) h₁
    _ = r ^ 3 • s y a := TensorSectionBilinear.tensorSection_smul_left M T W _ _ _
    _ = s y (r ^ 3 • (show Γ(T, W) from a)) := (TensorSectionBilinear.tensorSection_smul_right M T W _ _ _).symm
    _ = s y b := congrArg (s y) h₂.symm
    _ = _ := (TensorSections.tensorSection_restrict M T hk _ _).symm

private theorem tensorTrivialization_exists :
    ∃ g : O (B := B) ⟶ idealTensor F,
      ∀ i, g.app (U (B := B) i) (1 : Γ(P (B := B), U (B := B) i)) = localUnit F i :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := P (B := B))
    (idealTensor F) (U (B := B)) (relativeChartCover B).exists_mem (relativeOverlap B)
    (coordinateOpenOverlap_le_left (R := B)) (coordinateOpenOverlap_le_right (R := B))
    (coordinateOpenOverlap_eq (R := B)) (localUnit F) (localUnit_compatible F)).exists

private def tensorTrivialization := (tensorTrivialization_exists F).choose

private theorem tensorTrivialization_app (i : Fin 5) :
    (tensorTrivialization F).app (U (B := B) i) (1 : Γ(P (B := B), U (B := B) i)) = localUnit F i :=
  (tensorTrivialization_exists F).choose_spec i

variable [IsDomain B] (hF : (F : MvPolynomial (Fin 5) B) ≠ 0)

include hF

private def idealFrameIso (i : Fin 5) :
    (cubicIdealModule F).restrict (U (B := B) i).ι ≅ Line.Bundles.structureModule (U (B := B) i).toScheme :=
  Affine.OpenPrincipalIdealModule.BundleCycles.affineOpenPrincipalIdealModuleIso
    (cubicChartImmersion F) (cubicCoordinateOpen B i) (cubicChartEquation F i) (equation_kernel F i)
    (cubicChartEquation_regular F hF i)

private def unitFreeIso (Z : Scheme.{0}) :
    Line.Bundles.structureModule Z ≅ SheafOfModules.free (R := Z.ringCatSheaf) PUnit :=
  (coproductUniqueIso (fun _ : PUnit => Line.Bundles.structureModule Z)).symm

private def unitRestrictIso {Z Z' : Scheme.{0}} (f : Z' ⟶ Z) [IsOpenImmersion f] :
    (Line.Bundles.structureModule Z).restrict f ≅ Line.Bundles.structureModule Z' :=
  Scheme.Modules.restrictUnitIso f

private def tensorTrivializationTargetFrame (i : Fin 5) :
    (idealTensor F).restrict (U (B := B) i).ι ≅
      SheafOfModules.free (R := (U (B := B) i).toScheme.ringCatSheaf) PUnit :=
  let w := U (B := B) i
  restrictTensorSectionIso w.ι (cubicIdealModule F) (T (B := B)) ≪≫
    (idealFrameIso F hF i ⊗ᵢ TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := B) i 0 3) ≪≫
    tensorStructureUnitIso (Line.Bundles.structureModule w.toScheme) ≪≫ unitFreeIso w.toScheme

set_option backward.isDefEq.respectTransparency false in
private theorem tensorTrivialization_evaluation_bijective (i : Fin 5) :
    Function.Bijective ((tensorTrivialization F).app (U (B := B) i)) := by
  let w := U (B := B) i
  let M := cubicIdealModule F
  let s := idealFrame F i
  let t := relativeTwistFrameSection B i 3
  let p := TensorSections.tensorSection M (relativeTwist B 3) w
  let g := (sectionEvaluation (P (B := B)) w).map (tensorTrivialization F)
  let E := IdealEquationFrame.BundleCycles.schemeIdealEquationFrame (cubicChartImmersion F)
    w (cubicChartEquation F i) (cubicChartEquation_regular F hF i) (equation_kernel F i)
  have hE : Function.Bijective (fun r : Γ(P (B := B), w) => r • s) := E.symm.bijective
  have hg (r : Γ(P (B := B), w)) :
      g r = p (r • s) t := by
    have hOne : r • (1 : Γ(P (B := B), w)) = r := mul_one r
    calc
      _ = g (r • (1 : Γ(P (B := B), w))) := congrArg g hOne.symm
      _ = r • p s t := (g.hom.map_smul r (1 : Γ(P (B := B), w))).trans
        (congrArg (r • ·) (tensorTrivialization_app F i))
      _ = _ := (TensorSectionBilinear.tensorSection_smul_left M (relativeTwist B 3) w r s t).symm
  change Function.Bijective (fun r : Γ(P (B := B), w) => g r)
  rw [funext hg]
  exact (tensorWithRelativeFrame_bijective B M i 3).comp hE

set_option backward.isDefEq.respectTransparency false in
private theorem tensorTrivialization_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (U (B := B) i).ι).map (tensorTrivialization F)) := by
  let W := U (B := B) i
  let g := tensorTrivialization F
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback W.ι) g).mp
  refine isIso_of_bijective_top_of_free_frames (unitRestrictIso W.ι ≪≫ unitFreeIso W.toScheme)
    (tensorTrivializationTargetFrame F hF i) _ ?_
  change Function.Bijective (g.val.app (op (W.ι ''ᵁ ⊤)))
  exact (congrArg (fun V : (P (B := B)).Opens => Function.Bijective (g.val.app (op V)))
    W.ι_image_top.symm).mp (tensorTrivialization_evaluation_bijective F hF i)

private theorem tensorTrivialization_isIso : IsIso (tensorTrivialization F) := by
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
  intro x
  obtain ⟨i, hi⟩ := (relativeChartCover B).exists_mem x
  exact ⟨U (B := B) i, hi, tensorTrivialization_pullback_isIso F hF i⟩

set_option backward.isDefEq.respectTransparency false in
/-- The dual of the actual Cartier ideal is the cubic line bundle. -/
def cubicPoleModuleIso : cubicPoleModule F ≅ relativeTwist B 3 := by
  let X := P (B := B)
  let I := cubicIdealModule F
  let D := cubicPoleModule F
  let T := relativeTwist B 3
  let : IsIso (tensorTrivialization F) := tensorTrivialization_isIso F hF
  let hI : Invertible.Scheme.Modules.IsInvertible I :=
    ⟨Fin 5, U (B := B), MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := B),
      fun i => ⟨((Scheme.Modules.restrictFunctorIsoPullback (U (B := B) i).ι).symm.app I) ≪≫
        idealFrameIso F hF i⟩⟩
  let e : I ⊗ D ≅ Invertible.Scheme.Modules.unitObj X :=
    TensorSections.monoidalTensorObjIso I D ≪≫ InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hI
  exact (tensorStructureUnitIso D).symm ≪≫ (Iso.refl D ⊗ᵢ asIso (tensorTrivialization F)) ≪≫
    (α_ D I T).symm ≪≫ (BraidedCategory.braiding D I ⊗ᵢ Iso.refl T) ≪≫
    ((e ≪≫ (TensorSections.monoidalUnitObjIso X).symm) ⊗ᵢ Iso.refl T) ≪≫ λ_ T

#print axioms cubicPoleModuleIso

end

end MumfordUpstream.CubicAlgebraicPoleLine
