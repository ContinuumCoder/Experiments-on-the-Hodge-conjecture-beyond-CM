import MumfordUpstream.CartierStrictToRelaxedComparison
import MumfordUpstream.CartierRegularNumeratorComparison
import MumfordUpstream.CartierDoublePoleRegularComparison
import MumfordUpstream.CartierTautologicalAffine
import MumfordUpstream.CartierPoleComplementRegularMaps

/-! The degree-five logarithmic-to-relaxed coefficient preserves the
regular inclusion over the divisor complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9000

local instance cartierStrictRelaxedRegularMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance cartierStrictRelaxedRegularSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

attribute [local instance] sectionAlgebra

variable {Z : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Z.left} [IsClosedImmersion i]
  {E : Z.left.IdealSheafData}

private abbrev H (I : Z.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Z.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Z I.subschemeι q hI
private abbrev P := poleLine Z i.ker.subschemeι
private abbrev C := CartierRelaxedSectionChart Z i E
private abbrev B := Opens.IsBasis (Set.range (fun U : C (i := i) (E := E) => U.U.1))
private abbrev s := dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion i.ker.subschemeι)

theorem regularToCartierLogModule_comp_additional (hE : H E) (hT : H (i.ker*E))
    (hB : B (i := i) (E := E)) (q : ℕ) :
    regularToCartierLogModule Z E.subschemeι q hE ≫
      cartierLogAdditionalDivisorInclusion hE hT q (CartierRelaxedSectionChart.additional_isBasis hB) =
    regularToCartierLogModule Z (i.ker*E).subschemeι q hT := by
  apply ModuleSheafBasisGluing.hom_ext (fun U : C (i := i) (E := E) => U.U.1) hB
  intro c x
  let U := c.additional
  obtain ⟨w,rfl⟩ := (ordinaryFrame_bijective U.base q).surjective x
  let α := regularToCartierLogModule Z E.subschemeι q hE
  let β := regularToCartierLogModule Z (i.ker*E).subschemeι q hT
  let f := cartierLogAdditionalDivisorInclusion hE hT q (CartierRelaxedSectionChart.additional_isBasis hB)
  let v := ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app
    (exteriorModulePresheaf Z q)).app (op U.U.1) w
  change f.val.app (op U.U.1) (α.val.app (op U.U.1) v) = β.val.app (op U.U.1) v
  have h₀ : α.val.app (op U.U.1) v = U.base.sections hE q (regularLogNumerator q U.t w) :=
    regularToCartierLogModule_affineNumerator Z E.subschemeι q U.U U.t
      U.base.conormal_principal U.t_regular hE w
  have h₁ : β.val.app (op U.U.1) v = U.total.sections hT q (regularLogNumerator q (U.g*U.t) w) :=
    regularToCartierLogModule_affineNumerator Z (i.ker*E).subschemeι q U.U (U.g*U.t)
      U.total.conormal_principal (U.g_regular.mul U.t_regular) hT w
  rw [h₀,h₁,show f.val.app (op U.U.1) (U.base.sections hE q (regularLogNumerator q U.t w)) = _
      from cartierLogAdditionalDivisorInclusion_app hE hT q
        (CartierRelaxedSectionChart.additional_isBasis hB) U _]
  apply congrArg (U.total.sections hT q)
  apply Subtype.ext
  change U.g • (U.t • w) = (U.g*U.t) • w
  exact smul_smul _ _ _

theorem cartierAdditionalDivisor_comp_strictLogToRelaxedFive (hE : H E) (hT : H (i.ker*E))
    (hB : B (i := i) (E := E)) :
    cartierLogAdditionalDivisorInclusion hE hT 5 (CartierRelaxedSectionChart.additional_isBasis hB) ≫
      strictLogToRelaxedFive hE hT hB =
    tensorDoubleWithSection (s (i := i)) (L E hE 5) := by
  apply ModuleSheafBasisGluing.hom_ext (fun U : C (i := i) (E := E) => U.U.1) hB
  intro c x
  let U := c.additional
  obtain ⟨w,rfl⟩ := (U.base.sections hE 5).surjective x
  let f := cartierLogAdditionalDivisorInclusion hE hT 5 (CartierRelaxedSectionChart.additional_isBasis hB)
  let g := strictLogToRelaxedFive hE hT hB
  let W := U.U.1
  let S := L E hE 5
  let p := U.strictPoleFrame
  let z : Γ(S,W) := U.base.sections hE 5 w
  change g.val.app (op W) (f.val.app (op W) z) =
    (tensorDoubleWithSection (s (i := i)) S).val.app (op W) z
  rw [show f.val.app (op W) z = U.total.sections hT 5 (logNumeratorAdditionalDivisor 5 U.g U.t w)
      from cartierLogAdditionalDivisorInclusion_app hE hT 5
        (CartierRelaxedSectionChart.additional_isBasis hB) U w]
  rw [show g.val.app (op W) _ = U.relaxedDoubleSections hE 5
      (strictLogToRelaxed U.base.frame 5 U.g U.t c.boundaryRegularOnStrict c.normalRegularOnBoundary 1
        (logNumeratorAdditionalDivisor 5 U.g U.t w)) from strictLogToRelaxedFive_app hE hT hB c _]
  have hn : strictLogToRelaxed U.base.frame 5 U.g U.t c.boundaryRegularOnStrict c.normalRegularOnBoundary 1
        (logNumeratorAdditionalDivisor 5 U.g U.t w) = U.g^2 • w := by
    apply Subtype.ext
    change U.g^1 • (U.g • w.val) = U.g^2 • w.val
    rw [pow_one,smul_smul,pow_two]
  rw [hn,map_smul,tensorDoubleWithSection_app]
  have he := cartierTautologicalSection_affine i.ker.subschemeι U.U U.g U.strictIdeal_kernel U.g_regular
  change ((TensorSections.monoidalUnitObjIso Z.left).inv ≫ s (i := i)).val.app (op W) (1 : Γ(Z.left,W)) =
      U.g • p at he
  rw [he]
  change U.g^2 • TensorSections.tensorSection S (P (i := i) ⊗ P (i := i)) W z
      (TensorSections.tensorSection (P (i := i)) (P (i := i)) W p p) =
    TensorSections.tensorSection S (P (i := i) ⊗ P (i := i)) W z
      (TensorSections.tensorSection (P (i := i)) (P (i := i)) W (U.g • p) (U.g • p))
  have h₀ := TensorSectionBilinear.tensorSection_smul_left (P (i := i)) (P (i := i)) W U.g p (U.g • p)
  have h₁ := TensorSectionBilinear.tensorSection_smul_right (P (i := i)) (P (i := i)) W U.g p p
  rw [h₀,h₁,smul_smul,← pow_two,TensorSectionBilinear.tensorSection_smul_right]

theorem strictlyRelaxedFive_comp_regular (hE : H E) (hT : H (i.ker*E)) (hB : B (i := i) (E := E)) :
    regularToCartierLogModule Z (i.ker*E).subschemeι 5 hT ≫ strictLogToRelaxedFive hE hT hB =
    regularToCartierLogModule Z E.subschemeι 5 hE ≫ tensorDoubleWithSection (s (i := i)) (L E hE 5) := by
  rw [← regularToCartierLogModule_comp_additional hE hT hB 5,Category.assoc,
    cartierAdditionalDivisor_comp_strictLogToRelaxedFive hE hT hB]

theorem strictlyRelaxedFive_comp_complement
    (hE : H E) (hG : H i.ker) (hT : H (i.ker*E)) (hB : B (i := i) (E := E))
    (V : Z.left.Opens) (hV₀ : ∀ x : E.subscheme, E.subschemeι x ∉ V)
    (hV₁ : ∀ x : i.ker.subscheme, i.ker.subschemeι x ∉ V)
    (hV : ∀ x : (i.ker*E).subscheme,
      (i.ker*E).subschemeι x ∉ (cartierComplementInclusion Z V).left.opensRange) :
    strictLogToRelaxedFive hE hT hB ≫ relaxedDoubleComplementMap Z E i.ker V hV₀ hV₁ hE hG 5 =
      cartierLogAlgebraicComplementMap (cartierComplementInclusion Z V) (i.ker*E).subschemeι 5 hT hV := by
  let r := regularToCartierLogModule Z (i.ker*E).subschemeι 5 hT
  let : IsIso ((Scheme.Modules.restrictFunctor V.ι).map r) :=
    regularToCartierLogModule_restrict_isIso Z (i.ker*E).subschemeι V.ι 5 hT hV
  apply moduleMapToOpen_ext_of_precomp V r
  change r ≫ strictLogToRelaxedFive hE hT hB ≫ _ = _
  rw [← Category.assoc,strictlyRelaxedFive_comp_regular]
  rw [Category.assoc,relaxedDoubleComplementMap_comp_regular]
  rw [cartierLogAlgebraicComplementMap_comp_regular,exteriorModuleSheafToPushforward_eq_openAdjunct]

#print axioms strictlyRelaxedFive_comp_regular
#print axioms strictlyRelaxedFive_comp_complement

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
