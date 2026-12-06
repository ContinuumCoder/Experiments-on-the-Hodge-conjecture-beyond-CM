import MumfordUpstream.CubicNewtonStrictIdealOnFaces
import MumfordUpstream.CubicNewtonShiftedPoleFrame
import MumfordUpstream.CubicNewtonCartierFourModule
import MumfordUpstream.CartierRelaxedPoleModules
import MumfordUpstream.CartierAffineSinglePoleFrame
import MumfordUpstream.CubicProjectiveTensorSectionLinear

/-! On the Newton modification, a pole along the strict divisor
shifts each of the five exceptional logarithmic coefficients by its
extracted monomial. The identifications respect the actual overlap maps. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric AlgebraicExteriorModuleSheaf
open MumfordUpstream.SchemeFiniteProductSections MumfordUpstream.CubicProjectiveTensorSectionLinear
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

private abbrev X := witnessNewtonScheme
private abbrev Z : Over complexBase := Over.mk witnessNewtonToComplex
private abbrev R (S : NewtonFace) := Γ(X,openFace S)
private abbrev U (S : NewtonFace) : X.affineOpens := ⟨openFace S,isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩
private abbrev N₀ := newtonExceptionalLogForms 4
private abbrev h₀ (k : Fin 5) := zeroPoleHeight (fourHeightIndex k)
abbrev newtonShiftedFourCoefficient (k : Fin 5) := RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (h₀ k) 1)
private abbrev M := ∏ᶜ newtonShiftedFourCoefficient

local instance newtonRelaxedFourMonoidal : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev F := normalizedLocalPolynomial κ δ f + G
private abbrev I := newtonStrictIdeal (F κ δ f G)
private abbrev P := poleLine Z (I κ δ f G).subschemeι
private abbrev N := N₀ ⊗ P κ δ f G

private abbrev g (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :=
  newtonStrictSection (F κ δ f G) S a ha

include hκ ht hG in
private theorem g_principal (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    RingHom.ker ((I κ δ f G).subschemeι.app (openFace S)).hom = Ideal.span {g κ δ f G S a ha} := by
  rw [← Scheme.Hom.ker_apply (I κ δ f G).subschemeι (U S), Scheme.IdealSheafData.ker_subschemeι]
  exact newtonStrictIdeal_face_principal κ δ f hκ ht G hG S a ha

private def poleFrame (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) : Γ(P κ δ f G,openFace S) :=
  affineCartierNormalizedDual (I κ δ f G).subschemeι (U S) (g κ δ f G S a ha)
    (g_principal κ δ f hκ ht G hG S a ha) (newtonStrictSection_isRegular κ δ f hκ ht G hG S a ha)

private def poleTensorEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(N₀,openFace S) ≃ₗ[R S] Γ(N κ δ f G,openFace S) :=
  LinearEquiv.ofBijective (tensorSectionLinearLeft N₀ (P κ δ f G) (openFace S) (poleFrame κ δ f hκ ht G hG S a ha))
    (affineCartierNormalizedDual_tensor_bijective (I κ δ f G).subschemeι N₀ (U S) (g κ δ f G S a ha)
      (g_principal κ δ f hκ ht G hG S a ha) (newtonStrictSection_isRegular κ δ f hκ ht G hG S a ha))

private def zeroEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceFourCoefficientSections S ≃ₗ[R S] Γ(N₀,openFace S) :=
  LinearEquiv.ofBijective (newtonFourCoefficientCartierLinear S a ha)
    ((newtonExceptionalLogSection_bijective 4 S a ha).comp (newtonFourNumeratorOnFaceEquiv S a ha).bijective)

private def shiftEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceFourCoefficientSections S ≃ₗ[R S] (∀ i, Γ(newtonShiftedFourCoefficient i,openFace S)) :=
  LinearEquiv.piCongrRight (fun i => shiftedPoleSectionLinearEquiv (h₀ i) S a ha 1)

def newtonRelaxedFourSectionEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(M,openFace S) ≃ₗ[R S] Γ(N κ δ f G,openFace S) :=
  (sectionsEquiv newtonShiftedFourCoefficient (openFace S)).trans
    ((shiftEquiv S a ha).symm.trans ((zeroEquiv S a ha).trans (poleTensorEquiv κ δ f hκ ht G hG S a ha)))

private theorem shiftEquiv_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b) (x : faceFourCoefficientSections T) :
    (fun k => (newtonShiftedFourCoefficient k).presheaf.map (homOfLE (openFace_le h)).op
      (shiftEquiv T a ha x k)) =
    shiftEquiv S b hb ((newtonStrictSectionUnit S a b (h.trans ha) hb).val • faceFourCoefficientRestriction h x) := by
  funext i
  change (newtonShiftedFourCoefficient i).presheaf.map (homOfLE (openFace_le h)).op
      (shiftedPoleSection T a ha (h₀ i) 1 (x i)) =
    shiftedPoleSection S b hb (h₀ i) 1 ((newtonStrictSectionUnit S a b (h.trans ha) hb).val •
      (newtonFourCoefficientModule i).presheaf.map (homOfLE (openFace_le h)).op (x i))
  rw [shiftedPoleSection_restrict h a ha]
  symm
  apply shiftedPoleSection_overlap
  rw [faceCoefficientExpansion_smul,pow_one]
  change (rayRingToLaurent S ((faceSectionRingIso S).hom ((faceSectionRingIso S).inv
    (faceHeightTransition S a b (h.trans ha) hb rayMinimum).val))) * _ = _
  rw [Iso.inv_hom_id_apply]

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

theorem newtonRelaxedFourSectionEquiv_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b) (x : Γ(M,openFace T)) :
    newtonRelaxedFourSectionEquiv κ δ f hκ ht G hG S b hb (M.presheaf.map (homOfLE (openFace_le h)).op x) =
      (N κ δ f G).presheaf.map (homOfLE (openFace_le h)).op
        (newtonRelaxedFourSectionEquiv κ δ f hκ ht G hG T a ha x) := by
  let p := (shiftEquiv T a ha).symm (sectionsEquiv newtonShiftedFourCoefficient (openFace T) x)
  let z := faceFourCoefficientRestriction h p
  let u := (newtonStrictSectionUnit S a b (h.trans ha) hb).val
  let Q := P κ δ f G
  let pT := poleFrame κ δ f hκ ht G hG T a ha
  let pS := poleFrame κ δ f hκ ht G hG S b hb
  let wT := zeroEquiv T a ha p
  let wS := zeroEquiv S b hb z
  have hRes : (shiftEquiv S b hb).symm
      (sectionsEquiv newtonShiftedFourCoefficient (openFace S) (M.presheaf.map (homOfLE (openFace_le h)).op x)) =
        u • z := by
    apply (shiftEquiv S b hb).injective
    rw [LinearEquiv.apply_symm_apply]
    refine (funext (fun i => sectionsEquiv_restrict newtonShiftedFourCoefficient (openFace_le h) x i)).trans ?_
    have ht' := shiftEquiv_restrict h a b ha hb p
    dsimp only [p] at ht'
    rwa [LinearEquiv.apply_symm_apply] at ht'
  have hZero : N₀.presheaf.map (homOfLE (openFace_le h)).op wT = wS :=
    newtonFourCoefficientCartierLinear_restrict h a b ha hb p
  change TensorSections.tensorSection N₀ Q (openFace S)
      (zeroEquiv S b hb ((shiftEquiv S b hb).symm
        (sectionsEquiv newtonShiftedFourCoefficient (openFace S) (M.presheaf.map (homOfLE (openFace_le h)).op x)))) pS =
    (N κ δ f G).presheaf.map (homOfLE (openFace_le h)).op
      (TensorSections.tensorSection N₀ Q (openFace T) wT pT)
  rw [hRes,map_smul]
  refine (TensorSectionBilinear.tensorSection_smul_left N₀ Q (openFace S) u wS pS).trans ?_
  refine (TensorSectionBilinear.tensorSection_smul_right N₀ Q (openFace S) u wS pS).symm.trans ?_
  have hp : Q.presheaf.map (homOfLE (openFace_le h)).op pT = u • pS :=
    poleFrame_restrict κ δ f hκ ht G hG h a b ha hb
  exact (congrArg₂ (TensorSections.tensorSection N₀ Q (openFace S)) hZero.symm hp.symm).trans
    (TensorSections.tensorSection_restrict N₀ Q (openFace_le h) wT pT).symm

#print axioms newtonRelaxedFourSectionEquiv
#print axioms newtonRelaxedFourSectionEquiv_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
