import Mumford.CubicNativeLaurentCommonFrame
import Mumford.CubicNativeNewtonFaceFour
import Mumford.CubicToricZeroPoleH2

/-! The native torus forms of coefficient sections are compatible
with restriction on every face inclusion. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

abbrev faceFourCoefficientSections (S : NewtonFace) :=
  ∀ k : Fin 5, Γ(zeroPoleCoefficient (fourHeightIndex k), openFace S)

def faceFourLaurent (S : NewtonFace) (x : faceFourCoefficientSections S) (k : Fin 5) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion
    (zeroPoleHeight (fourHeightIndex k)) S (x k))

def faceFourCoefficientRestriction {S T : NewtonFace} (h : S ≤ T) (x : faceFourCoefficientSections T) :
    faceFourCoefficientSections S :=
  fun k => (zeroPoleCoefficient (fourHeightIndex k)).presheaf.map (homOfLE (openFace_le h)).op (x k)

theorem faceFourLaurent_restrict {S T : NewtonFace} (h : S ≤ T) (x : faceFourCoefficientSections T) :
    faceFourLaurent S (faceFourCoefficientRestriction h x) = faceFourLaurent T x := by
  funext k
  unfold faceFourLaurent faceFourCoefficientRestriction
  rw [RayHeight.toricCoefficientSectionExpansion_restrict _ h]

abbrev faceTopCoefficientSections (S : NewtonFace) :=
  Γ(zeroPoleCoefficient 5, openFace S)

def faceTopLaurent (S : NewtonFace) (x : faceTopCoefficientSections S) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) S x)

theorem faceTopLaurent_restrict {S T : NewtonFace} (h : S ≤ T) (x : faceTopCoefficientSections T) :
    faceTopLaurent S ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op x) =
      faceTopLaurent T x := by
  unfold faceTopLaurent
  rw [RayHeight.toricCoefficientSectionExpansion_restrict _ h]

def faceFourCoefficientToCommonForm (S : NewtonFace) (x : faceFourCoefficientSections S) :
    ⋀[LaurentRing]^4 Ω[LaurentRing⁄ℂ] :=
  intrinsicLaurentFour (faceFourLaurent S x)

def faceTopCoefficientToCommonForm (S : NewtonFace) (x : faceTopCoefficientSections S) :
    ⋀[LaurentRing]^5 Ω[LaurentRing⁄ℂ] :=
  intrinsicLaurentTop (faceTopLaurent S x)

theorem intrinsicLaurentTop_injective : Function.Injective intrinsicLaurentTop := by
  intro x y h
  have h' := congrArg (formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv 0).toAlgHom) 5) h
  rw [intrinsicLaurentTop_restrict,intrinsicLaurentTop_restrict] at h'
  exact (originalLaurentTop_bijective 0).injective h'

theorem faceFourCoefficientToCommonForm_restrict {S T : NewtonFace} (h : S ≤ T)
    (x : faceFourCoefficientSections T) :
    faceFourCoefficientToCommonForm S (faceFourCoefficientRestriction h x) =
      faceFourCoefficientToCommonForm T x :=
  congrArg intrinsicLaurentFour (faceFourLaurent_restrict h x)

theorem faceTopCoefficientToCommonForm_restrict {S T : NewtonFace} (h : S ≤ T)
    (x : faceTopCoefficientSections T) :
    faceTopCoefficientToCommonForm S ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op x) =
      faceTopCoefficientToCommonForm T x :=
  congrArg intrinsicLaurentTop (faceTopLaurent_restrict h x)

theorem faceFourCoefficientToCommonForm_chartRange (a : Fin 29) (S : NewtonFace)
    (hS : S ≤ maximalFace a) (x : faceFourCoefficientSections S) :
    ∀ s, (nativeMixedFourBasis a (chartBoundaryIndices a)).repr
      (formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 4
        (faceFourCoefficientToCommonForm S x)) s ∈ Set.range (nativeFaceToTorus a S) := by
  rw [faceFourCoefficientToCommonForm,intrinsicLaurentFour_restrict,originalLaurentFour_face_range_iff a S hS]
  intro k u hu p hp
  have h := RayHeight.toricCoefficientSectionExpansion_support (zeroPoleHeight (fourHeightIndex k)) S
    (x k) u hu p hp
  simpa only [zeroPoleHeight_cast] using h

theorem faceTopCoefficientToCommonForm_chartRange (a : Fin 29) (S : NewtonFace)
    (hS : S ≤ maximalFace a) (x : faceTopCoefficientSections S) :
    ∀ s, (nativeMixedTopBasis a (chartBoundaryIndices a)).repr
      (formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 5
        (faceTopCoefficientToCommonForm S x)) s ∈ Set.range (nativeFaceToTorus a S) := by
  rw [faceTopCoefficientToCommonForm,intrinsicLaurentTop_restrict,originalLaurentTop_face_range_iff a S hS]
  intro u hu p hp
  have h := RayHeight.toricCoefficientSectionExpansion_support (zeroPoleHeight 5) S x u hu p hp
  simpa only [zeroPoleHeight_cast] using h

theorem faceFourCoefficientToCommonForm_exists_chart (a : Fin 29) (S : NewtonFace)
    (hS : S ≤ maximalFace a) (w : ⋀[NewtonChartTorus a]^4 Ω[NewtonChartTorus a⁄ℂ])
    (hw : ∀ s, (nativeMixedFourBasis a (chartBoundaryIndices a)).repr w s ∈
      Set.range (nativeFaceToTorus a S)) :
    ∃ x : faceFourCoefficientSections S,
      formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 4
        (faceFourCoefficientToCommonForm S x) = w := by
  obtain ⟨g,rfl⟩ := (originalLaurentFour_bijective a).surjective w
  have hg := (originalLaurentFour_face_range_iff a S hS g).mp hw
  have hSupp (k : Fin 5) : RayHeight.coefficientSupportsFace (zeroPoleHeight (fourHeightIndex k)) S (g k).coeff := by
    intro u hu p hp
    rw [zeroPoleHeight_cast]
    exact hg k u hu p hp
  choose x hx using fun k => RayHeight.exists_toricCoefficientSectionExpansion _ _ _ (hSupp k)
  refine ⟨x,?_⟩
  rw [faceFourCoefficientToCommonForm,intrinsicLaurentFour_restrict]
  congr 1
  funext k
  rw [faceFourLaurent,hx k,AddMonoidAlgebra.ofCoeff_coeff]

theorem faceTopCoefficientToCommonForm_exists_chart (a : Fin 29) (S : NewtonFace)
    (hS : S ≤ maximalFace a) (w : ⋀[NewtonChartTorus a]^5 Ω[NewtonChartTorus a⁄ℂ])
    (hw : ∀ s, (nativeMixedTopBasis a (chartBoundaryIndices a)).repr w s ∈
      Set.range (nativeFaceToTorus a S)) :
    ∃ x : faceTopCoefficientSections S,
      formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 5
        (faceTopCoefficientToCommonForm S x) = w := by
  obtain ⟨g,hg⟩ := (originalLaurentTop_bijective a).surjective w
  change nativeLaurentTorusEquiv a g • originalTorusVolume a = w at hg
  rw [← hg] at hw ⊢
  have hBound := (originalLaurentTop_face_range_iff a S hS g).mp hw
  have hSupp : RayHeight.coefficientSupportsFace (zeroPoleHeight 5) S g.coeff := by
    intro u hu p hp
    rw [zeroPoleHeight_cast]
    exact hBound u hu p hp
  obtain ⟨x,hx⟩ := RayHeight.exists_toricCoefficientSectionExpansion _ _ _ hSupp
  refine ⟨x,?_⟩
  rw [faceTopCoefficientToCommonForm,intrinsicLaurentTop_restrict,faceTopLaurent,
    hx,AddMonoidAlgebra.ofCoeff_coeff]

#print axioms faceFourCoefficientToCommonForm_restrict
#print axioms faceTopCoefficientToCommonForm_restrict
#print axioms faceFourCoefficientToCommonForm_chartRange
#print axioms faceTopCoefficientToCommonForm_chartRange
#print axioms faceFourCoefficientToCommonForm_exists_chart
#print axioms faceTopCoefficientToCommonForm_exists_chart

end
end Mumford.Cubic.Toric
