import MumfordUpstream.CubicNewtonStrictIdealOnFaces
import MumfordUpstream.CubicNewtonShiftedPoleFrame
import MumfordUpstream.CubicNewtonCartierTopVanishing
import MumfordUpstream.CartierAffineDualTensorBijection
import MumfordUpstream.CubicProjectiveTensorSectionLinear

/-! The square of the strict pole frame shifts the logarithmic
volume coefficient by twice the extracted Newton monomial. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric AlgebraicExteriorModuleSheaf
open MumfordUpstream.CubicProjectiveTensorSectionLinear
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private abbrev X := witnessNewtonScheme
private abbrev Z : Over complexBase := Over.mk witnessNewtonToComplex
private abbrev R (S : NewtonFace) := Γ(X,openFace S)
private abbrev U (S : NewtonFace) : X.affineOpens := ⟨openFace S,isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩
private abbrev L := newtonExceptionalLogForms 5
private abbrev h₀ := zeroPoleHeight 5
abbrev newtonShiftedTopCoefficient := RayHeight.witnessToricCoefficientModule (shiftedPoleHeight h₀ 2)

local instance newtonRelaxedTopMonoidal (V : Scheme.{0}) : MonoidalCategory V.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory V

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev F := normalizedLocalPolynomial κ δ f + G
private abbrev I := newtonStrictIdeal (F κ δ f G)
private abbrev P := poleLine Z (I κ δ f G).subschemeι
private abbrev N := L ⊗ (P κ δ f G ⊗ P κ δ f G)
private abbrev g (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) := newtonStrictSection (F κ δ f G) S a ha

include hκ ht hG in
private theorem g_principal (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    RingHom.ker ((I κ δ f G).subschemeι.app (openFace S)).hom = Ideal.span {g κ δ f G S a ha} := by
  rw [← Scheme.Hom.ker_apply (I κ δ f G).subschemeι (U S), Scheme.IdealSheafData.ker_subschemeι]
  exact newtonStrictIdeal_face_principal κ δ f hκ ht G hG S a ha

private def poleFrame (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) : Γ(P κ δ f G,openFace S) :=
  affineCartierNormalizedDual (I κ δ f G).subschemeι (U S) (g κ δ f G S a ha)
    (g_principal κ δ f hκ ht G hG S a ha) (newtonStrictSection_isRegular κ δ f hκ ht G hG S a ha)

private def squaredPoleTensorEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(L,openFace S) ≃ₗ[R S] Γ(N κ δ f G,openFace S) :=
  LinearEquiv.ofBijective
    (tensorSectionLinearLeft L (P κ δ f G ⊗ P κ δ f G) (openFace S)
      (TensorSections.tensorSection (P κ δ f G) (P κ δ f G) (openFace S)
        (poleFrame κ δ f hκ ht G hG S a ha) (poleFrame κ δ f hκ ht G hG S a ha)))
    (affineCartierNormalizedDual_squaredTensor_bijective (I κ δ f G).subschemeι L (U S)
      (g κ δ f G S a ha) (g_principal κ δ f hκ ht G hG S a ha)
      (newtonStrictSection_isRegular κ δ f hκ ht G hG S a ha))

private def zeroEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceTopCoefficientSections S ≃ₗ[R S] Γ(L,openFace S) :=
  LinearEquiv.ofBijective (newtonTopCoefficientCartierLinear S a ha)
    ((newtonExceptionalLogSection_bijective 5 S a ha).comp (newtonTopNumeratorOnFaceEquiv S a ha).bijective)

def newtonRelaxedTopSectionEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(newtonShiftedTopCoefficient,openFace S) ≃ₗ[R S] Γ(N κ δ f G,openFace S) :=
  (shiftedPoleSectionLinearEquiv h₀ S a ha 2).symm.trans
    ((zeroEquiv S a ha).trans (squaredPoleTensorEquiv κ δ f hκ ht G hG S a ha))

private theorem poleFrame_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    (P κ δ f G).presheaf.map (homOfLE (openFace_le h)).op (poleFrame κ δ f hκ ht G hG T a ha) =
      (newtonStrictSectionUnit S a b (h.trans ha) hb).val • poleFrame κ δ f hκ ht G hG S b hb := by
  let u := newtonStrictSectionUnit S a b (h.trans ha) hb
  have he : X.presheaf.map (homOfLE (openFace_le h)).op (g κ δ f G T a ha) =
      (u⁻¹ : (R S)ˣ).val * g κ δ f G S b hb := by
    have hg : g κ δ f G S b hb = u.val * g κ δ f G S a (h.trans ha) :=
      newtonStrictSection_transition κ δ f hκ ht G hG S a b (h.trans ha) hb
    exact (newtonStrictSection_restrict (F κ δ f G) h a ha).trans (by
      rw [hg,← mul_assoc,Units.inv_mul,one_mul])
  exact affineCartierNormalizedDual_restrict (I κ δ f G).subschemeι (U T) (U S) (openFace_le h)
    (g κ δ f G T a ha) (g κ δ f G S b hb) u⁻¹
    (g_principal κ δ f hκ ht G hG T a ha) (newtonStrictSection_isRegular κ δ f hκ ht G hG T a ha)
    (g_principal κ δ f hκ ht G hG S b hb) (newtonStrictSection_isRegular κ δ f hκ ht G hG S b hb) he

theorem newtonRelaxedTopSectionEquiv_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b) (x : Γ(newtonShiftedTopCoefficient,openFace T)) :
    newtonRelaxedTopSectionEquiv κ δ f hκ ht G hG S b hb
      (newtonShiftedTopCoefficient.presheaf.map (homOfLE (openFace_le h)).op x) =
      (N κ δ f G).presheaf.map (homOfLE (openFace_le h)).op
        (newtonRelaxedTopSectionEquiv κ δ f hκ ht G hG T a ha x) := by
  let p := (shiftedPoleSectionLinearEquiv h₀ T a ha 2).symm x
  let z := (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op p
  let u := (newtonStrictSectionUnit S a b (h.trans ha) hb).val
  let Q := P κ δ f G
  let pT := poleFrame κ δ f hκ ht G hG T a ha
  let pS := poleFrame κ δ f hκ ht G hG S b hb
  let wT := zeroEquiv T a ha p
  let wS := zeroEquiv S b hb z
  have hx : x = shiftedPoleSection T a ha h₀ 2 p :=
    ((shiftedPoleSectionLinearEquiv h₀ T a ha 2).apply_symm_apply x).symm
  have hRes : (shiftedPoleSectionLinearEquiv h₀ S b hb 2).symm
      (newtonShiftedTopCoefficient.presheaf.map (homOfLE (openFace_le h)).op x) = u^2 • z := by
    apply (shiftedPoleSectionLinearEquiv h₀ S b hb 2).injective
    rw [LinearEquiv.apply_symm_apply, hx]
    change newtonShiftedTopCoefficient.presheaf.map (homOfLE (openFace_le h)).op
        (shiftedPoleSection T a ha h₀ 2 p) =
      shiftedPoleSection S b hb h₀ 2 (u^2 • z)
    rw [shiftedPoleSection_restrict h a ha]
    symm
    apply shiftedPoleSection_overlap
    rw [faceCoefficientExpansion_smul,map_pow]
    change (rayRingToLaurent S ((faceSectionRingIso S).hom ((faceSectionRingIso S).inv
      (faceHeightTransition S a b (h.trans ha) hb rayMinimum).val)))^2 * _ = _
    rw [Iso.inv_hom_id_apply]
  have hZero : L.presheaf.map (homOfLE (openFace_le h)).op wT = wS :=
    newtonTopCoefficientCartierLinear_restrict h a b ha hb p
  have hp : Q.presheaf.map (homOfLE (openFace_le h)).op pT = u • pS :=
    poleFrame_restrict κ δ f hκ ht G hG h a b ha hb
  change TensorSections.tensorSection L (Q ⊗ Q) (openFace S)
      (zeroEquiv S b hb ((shiftedPoleSectionLinearEquiv h₀ S b hb 2).symm
        (newtonShiftedTopCoefficient.presheaf.map (homOfLE (openFace_le h)).op x)))
      (TensorSections.tensorSection Q Q (openFace S) pS pS) =
    (N κ δ f G).presheaf.map (homOfLE (openFace_le h)).op
      (TensorSections.tensorSection L (Q ⊗ Q) (openFace T) wT
        (TensorSections.tensorSection Q Q (openFace T) pT pT))
  rw [hRes,map_smul]
  let s := TensorSections.tensorSection Q Q (openFace S) pS pS
  refine (TensorSectionBilinear.tensorSection_smul_left L (Q ⊗ Q) (openFace S) (u^2) wS s).trans ?_
  refine (TensorSectionBilinear.tensorSection_smul_right L (Q ⊗ Q) (openFace S) (u^2) wS s).symm.trans ?_
  have hSquare : (Q ⊗ Q).val.map (homOfLE (openFace_le h)).op
      (TensorSections.tensorSection Q Q (openFace T) pT pT) = u^2 • s := by
    have hp' : Q.val.map (homOfLE (openFace_le h)).op pT = u • pS := hp
    rw [TensorSections.tensorSection_restrict Q Q (openFace_le h), hp',
      TensorSectionBilinear.tensorSection_smul_both, pow_two]
  exact (congrArg₂ (TensorSections.tensorSection L (Q ⊗ Q) (openFace S)) hZero.symm hSquare.symm).trans
    (TensorSections.tensorSection_restrict L (Q ⊗ Q) (openFace_le h) wT
      (TensorSections.tensorSection Q Q (openFace T) pT pT)).symm

#print axioms newtonRelaxedTopSectionEquiv
#print axioms newtonRelaxedTopSectionEquiv_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
