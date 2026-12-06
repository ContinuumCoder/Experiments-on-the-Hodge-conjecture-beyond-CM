import MumfordUpstream.AffineOpenModuleSectionValue
import MumfordUpstream.SchemeFiniteProductSections
import MumfordUpstream.CubicNewtonCartierFourVanishing
import MumfordUpstream.CubicNewtonCoefficientFaceGenerators
import Mumford.CubicToricCoefficientLineBundle

/-! The five ray-height coefficient modules give the actual
degree-four Cartier logarithmic module on the Newton modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.AffineModuleIsoFromSections MumfordUpstream.SchemeFiniteProductSections
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.OpenMapGluing
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

private abbrev X := witnessNewtonScheme
abbrev newtonFourCoefficientModule (i : Fin 5) := zeroPoleCoefficient (fourHeightIndex i)
private abbrev M := ∏ᶜ newtonFourCoefficientModule
private abbrev N := newtonExceptionalLogForms 4
private abbrev U := witnessNewtonMaximalOpens

local instance newtonCartierFourModuleComplex (S : NewtonFace) : Algebra ℂ Γ(X,openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

local instance : M.IsQuasicoherent := product_isQuasicoherent newtonFourCoefficientModule
  (fun i => (coefficientLineBundle (zeroPoleHeight (fourHeightIndex i))).isQuasicoherent)
local instance : N.IsQuasicoherent := newtonExceptionalLogForms_isQuasicoherent 4

private def fourSectionEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(M,openFace S) ≃ₗ[Γ(X,openFace S)] Γ(N,openFace S) :=
  (sectionsEquiv newtonFourCoefficientModule (openFace S)).trans
    (LinearEquiv.ofBijective (newtonFourCoefficientCartierLinear S a ha)
      ((newtonExceptionalLogSection_bijective 4 S a ha).comp (newtonFourNumeratorOnFaceEquiv S a ha).bijective))

private theorem fourSectionEquiv_restrict {S T : NewtonFace} (a b : Fin 29)
    (h : S ≤ T) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b) (x : Γ(M,openFace T)) :
    fourSectionEquiv S b hb (M.presheaf.map (homOfLE (openFace_le h)).op x) =
    N.presheaf.map (homOfLE (openFace_le h)).op (fourSectionEquiv T a ha x) := by
  let y := sectionsEquiv newtonFourCoefficientModule (openFace T) x
  have hy : sectionsEquiv newtonFourCoefficientModule (openFace S)
      (M.presheaf.map (homOfLE (openFace_le h)).op x) = faceFourCoefficientRestriction h y := by
    funext i
    exact sectionsEquiv_restrict newtonFourCoefficientModule (openFace_le h) x i
  change newtonFourCoefficientCartierLinear S b hb
      (sectionsEquiv newtonFourCoefficientModule (openFace S) (M.presheaf.map (homOfLE (openFace_le h)).op x)) =
    N.presheaf.map (homOfLE (openFace_le h)).op (newtonFourCoefficientCartierLinear T a ha y)
  rw [hy]
  exact (newtonFourCoefficientCartierLinear_restrict h a b ha hb y).symm

private theorem four_span_restriction (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Submodule.span Γ(X,openFace S) (range (M.presheaf.map (homOfLE (openFace_le ha)).op)) = ⊤ := by
  classical
  let T := maximalFace a
  let rmap := M.presheaf.map (homOfLE (openFace_le ha)).op
  let eS := sectionsEquiv newtonFourCoefficientModule (openFace S)
  let eT := sectionsEquiv newtonFourCoefficientModule (openFace T)
  let z (i : Fin 5) := coefficientFaceGenerator (zeroPoleHeight (fourHeightIndex i)) T a le_rfl
  let e_i (i : Fin 5) : ∀ j, Γ(newtonFourCoefficientModule j,openFace T) := Pi.single i (z i)
  let w (i : Fin 5) := eT.symm (e_i i)
  apply top_unique
  intro x _
  choose r hr using fun i => exists_coefficientFace_smul_chartGenerator
    (zeroPoleHeight (fourHeightIndex i)) S a ha (eS x i)
  have hz (i j : Fin 5) : eS (rmap (w i)) j =
      (newtonFourCoefficientModule j).presheaf.map (homOfLE (openFace_le ha)).op (e_i i j) := by
    exact (sectionsEquiv_restrict newtonFourCoefficientModule (openFace_le ha) (w i) j).trans
      (congrArg ((newtonFourCoefficientModule j).presheaf.map (homOfLE (openFace_le ha)).op)
        (congrFun (eT.apply_symm_apply (e_i i)) j))
  have hx : (∑ i : Fin 5, r i • rmap (w i)) = x := by
    apply eS.injective
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hz]
    rw [Finset.sum_eq_single j]
    · simpa only [e_i,Pi.single_eq_same] using hr j
    · intro i _ hij
      simp only [e_i,Pi.single_eq_of_ne hij.symm, map_zero, smul_zero]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  rw [← hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w i,rfl⟩)

private def fourChartIso (a : Fin 29) : M.restrict (U a).ι ≅ N.restrict (U a).ι := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  exact isoOnOpenOfSections (U a) (fourSectionEquiv (maximalFace a) a le_rfl)

private theorem fourChartIso_face (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    moduleMapOnOpen (U a) (fourChartIso a).hom (openFace S) (openFace_le ha) =
      (fourSectionEquiv S b hb).toLinearMap := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  apply isoOnOpenOfSections_restriction (U a) (openFace_le ha) _ _ (four_span_restriction S a ha)
  exact fourSectionEquiv_restrict a b ha le_rfl hb

private theorem fourChartIso_agree (a b : Fin 29) (W : X.Opens)
    (hW : W = openFace (faceInter (maximalFace a) (maximalFace b)))
    (ha : W ≤ U a) (hb : W ≤ U b) :
    moduleMapOnOpen (U a) (fourChartIso a).hom W ha = moduleMapOnOpen (U b) (fourChartIso b).hom W hb := by
  subst W
  let S := faceInter (maximalFace a) (maximalFace b)
  let ha' : S ≤ maximalFace a := faceInter_le_left _ _
  let hb' : S ≤ maximalFace b := faceInter_le_right _ _
  exact (fourChartIso_face S a b ha' hb').trans (fourChartIso_face S b b hb' hb').symm

def newtonExceptionalFourModuleIso : M ≅ N :=
  glueIsoOfAffineOverlapValues U (fun x => Opens.mem_iSup.mp (witnessNewtonMaximalOpens_cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)))
    (fun a b => by rw [witnessNewtonMaximalOpens_inter]; exact isAffineOpen_opensRange _)
    (fun _ _ => inferInstance) fourChartIso
    (fun a b => fourChartIso_agree a b _ (witnessNewtonMaximalOpens_inter a b) inf_le_left inf_le_right)

#print axioms newtonExceptionalFourModuleIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
