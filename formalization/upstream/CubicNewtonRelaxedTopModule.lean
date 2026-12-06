import MumfordUpstream.CubicNewtonRelaxedTopSections
import MumfordUpstream.AffineOverlapModuleGluing
import MumfordUpstream.AffineOpenModuleSectionValue
import MumfordUpstream.CartierRelaxedDifferentialSheaf
import MumfordUpstream.CartierRelaxedPoleModules
import MumfordUpstream.CubicWitnessModificationSmooth

/-! The actual relaxed top sheaf on the Newton modification is the
coefficient line whose ordinary numerators vanish at the centre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace MvPolynomial MonoidalCategory
open Mumford.Cubic Mumford.Cubic.Toric AlgebraicExteriorModuleSheaf
open MumfordUpstream.AffineModuleIsoFromSections
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.OpenMapGluing
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private abbrev X := witnessNewtonScheme
private abbrev Z : Over complexBase := Over.mk witnessNewtonToComplex
private abbrev U := witnessNewtonMaximalOpens
private abbrev M := newtonShiftedTopCoefficient

local instance newtonRelaxedTopModuleMonoidal : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

def newtonRelaxedDoubleTop (F : MvPolynomial NewtonVariable ℂ) : X.Modules :=
  relaxedDoubleModule (Z := Z) (E := newtonExceptionalIdeal) (G := newtonStrictIdeal F)
    newtonExceptionalIdeal_isInvertible 5

private theorem relaxedTop_span_restriction (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Submodule.span Γ(X,openFace S) (range (M.presheaf.map (homOfLE (openFace_le ha)).op)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨r,hr⟩ := exists_coefficientFace_smul_chartGenerator doublePoleHeight S a ha x
  rw [← hr]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨coefficientFaceGenerator doublePoleHeight (maximalFace a) a le_rfl,rfl⟩)

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev F := normalizedLocalPolynomial κ δ f + G
private abbrev P := poleLine Z (newtonStrictIdeal (F κ δ f G)).subschemeι
private abbrev N := newtonRelaxedDoubleTop (F κ δ f G)

include hκ ht hG in
theorem newtonRelaxedDoubleTop_isQuasicoherent : (N κ δ f G).IsQuasicoherent := by
  let : Smooth Z.hom := witnessNewtonStructure_smooth
  let I := newtonStrictIdeal (F κ δ f G)
  let E := newtonExceptionalIdeal
  let L := newtonExceptionalLogForms 5
  let Q := P κ δ f G
  let : L.IsQuasicoherent := cartierLogModule_isQuasicoherent Z E.subschemeι 5 newtonExceptionalIdeal_isInvertible
  have hI := cartierIdealModule_isInvertible I.subschemeι (newtonStrictIdeal_cartier κ δ f hκ ht G hG)
  have hP : Invertible.Scheme.Modules.IsInvertible Q := hI.dual
  let : (L ⊗ Q).IsQuasicoherent := hP.tensorObj_isQuasicoherent
  let : ((L ⊗ Q) ⊗ Q).IsQuasicoherent := hP.tensorObj_isQuasicoherent
  exact (Quasicoherent.Scheme.Modules.isQuasicoherent X).prop_of_iso (α_ L Q Q)
    (inferInstanceAs (((L ⊗ Q) ⊗ Q).IsQuasicoherent))

private def relaxedTopChartIso (a : Fin 29) : M.restrict (U a).ι ≅ (N κ δ f G).restrict (U a).ι := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  let : (N κ δ f G).IsQuasicoherent := newtonRelaxedDoubleTop_isQuasicoherent κ δ f hκ ht G hG
  exact isoOnOpenOfSections (U a) (newtonRelaxedTopSectionEquiv κ δ f hκ ht G hG (maximalFace a) a le_rfl)

private theorem relaxedTopChartIso_face (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    moduleMapOnOpen (U a) (relaxedTopChartIso κ δ f hκ ht G hG a).hom (openFace S) (openFace_le ha) =
      (newtonRelaxedTopSectionEquiv κ δ f hκ ht G hG S b hb).toLinearMap := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  let : (N κ δ f G).IsQuasicoherent := newtonRelaxedDoubleTop_isQuasicoherent κ δ f hκ ht G hG
  apply isoOnOpenOfSections_restriction (U a) (openFace_le ha) _ _ (relaxedTop_span_restriction S a ha)
  exact newtonRelaxedTopSectionEquiv_restrict κ δ f hκ ht G hG ha a b le_rfl hb

private theorem relaxedTopChartIso_agree (a b : Fin 29) (W : X.Opens)
    (hW : W = openFace (faceInter (maximalFace a) (maximalFace b))) (ha : W ≤ U a) (hb : W ≤ U b) :
    moduleMapOnOpen (U a) (relaxedTopChartIso κ δ f hκ ht G hG a).hom W ha =
      moduleMapOnOpen (U b) (relaxedTopChartIso κ δ f hκ ht G hG b).hom W hb := by
  subst W
  let S := faceInter (maximalFace a) (maximalFace b)
  let ha' : S ≤ maximalFace a := faceInter_le_left _ _
  let hb' : S ≤ maximalFace b := faceInter_le_right _ _
  exact (relaxedTopChartIso_face κ δ f hκ ht G hG S a b ha' hb').trans
    (relaxedTopChartIso_face κ δ f hκ ht G hG S b b hb' hb').symm

/-- The actual global isomorphism on the Newton modification. -/
def newtonRelaxedTopModuleIso : doublePoleCoefficient ≅ N κ δ f G := by
  change M ≅ N κ δ f G
  let : (N κ δ f G).IsQuasicoherent := newtonRelaxedDoubleTop_isQuasicoherent κ δ f hκ ht G hG
  exact glueIsoOfAffineOverlapValues U (fun x => Opens.mem_iSup.mp (witnessNewtonMaximalOpens_cover.symm ▸
    (show x ∈ (⊤ : X.Opens) from trivial)))
    (fun a b => by rw [witnessNewtonMaximalOpens_inter]; exact isAffineOpen_opensRange _)
    (fun _ _ => inferInstance) (relaxedTopChartIso κ δ f hκ ht G hG)
    (fun a b => relaxedTopChartIso_agree κ δ f hκ ht G hG a b _ (witnessNewtonMaximalOpens_inter a b)
      inf_le_left inf_le_right)

#print axioms newtonRelaxedTopModuleIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
