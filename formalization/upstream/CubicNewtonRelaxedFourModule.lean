import MumfordUpstream.CubicNewtonRelaxedFourSections
import MumfordUpstream.CubicNewtonRelaxedFlatVanishing
import MumfordUpstream.CubicWitnessRelaxedComparison

/-! The actual relaxed degree-four sheaf on the Newton modification
is the product of the five simple-pole coefficient sheaves. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric AlgebraicExteriorModuleSheaf
open MumfordUpstream.AffineModuleIsoFromSections MumfordUpstream.SchemeFiniteProductSections
open MumfordUpstream.AffineFlatModuleCohomology MumfordUpstream.HigherDirectImageFaithfullyFlatLocal
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.OpenMapGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

private abbrev X := witnessNewtonScheme
private abbrev M := ∏ᶜ newtonShiftedFourCoefficient
private abbrev U := witnessNewtonMaximalOpens

private theorem shiftedHeight_eq_simple (k : Fin 5) :
    shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1 = simplePoleHeight k := by
  funext i
  simp [shiftedPoleHeight,zeroPoleHeight,simplePoleHeight,oldBoundaryOffset]

local instance : M.IsQuasicoherent := product_isQuasicoherent newtonShiftedFourCoefficient
  (fun i => (coefficientLineBundle (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex i)) 1)).isQuasicoherent)

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev F := normalizedLocalPolynomial κ δ f + G
private abbrev N := newtonRelaxedSimpleFour (F κ δ f G)
private abbrev height (i : Fin 5) := shiftedPoleHeight (zeroPoleHeight (fourHeightIndex i)) 1

private theorem relaxedFour_span_restriction (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Submodule.span Γ(X,openFace S) (range (M.presheaf.map (homOfLE (openFace_le ha)).op)) = ⊤ := by
  classical
  let T := maximalFace a
  let rmap := M.presheaf.map (homOfLE (openFace_le ha)).op
  let eS := sectionsEquiv newtonShiftedFourCoefficient (openFace S)
  let eT := sectionsEquiv newtonShiftedFourCoefficient (openFace T)
  let eᵢ (i : Fin 5) : ∀ j, Γ(newtonShiftedFourCoefficient j,openFace T) :=
    Pi.single i (coefficientFaceGenerator (height i) T a le_rfl)
  let w (i : Fin 5) := eT.symm (eᵢ i)
  apply top_unique
  intro x _
  choose r hr using fun i => exists_coefficientFace_smul_chartGenerator (height i) S a ha (eS x i)
  have hz (i j : Fin 5) : eS (rmap (w i)) j =
      (newtonShiftedFourCoefficient j).presheaf.map (homOfLE (openFace_le ha)).op
        (eᵢ i j) := by
    exact (sectionsEquiv_restrict newtonShiftedFourCoefficient (openFace_le ha) (w i) j).trans
      (congrArg ((newtonShiftedFourCoefficient j).presheaf.map (homOfLE (openFace_le ha)).op)
        (congrFun (eT.apply_symm_apply _) j))
  have hx : (∑ i : Fin 5, r i • rmap (w i)) = x := by
    apply eS.injective
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hz]
    rw [Finset.sum_eq_single j]
    · simpa only [eᵢ,Pi.single_eq_same] using hr j
    · intro i _ hij
      simp only [eᵢ,Pi.single_eq_of_ne hij.symm,map_zero,smul_zero]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  rw [← hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w i,rfl⟩)

include hκ ht hG in
private theorem relaxedFour_quasicoherent : (N κ δ f G).IsQuasicoherent := by
  let Z := Over.mk witnessNewtonToComplex
  let I := newtonStrictIdeal (F κ δ f G)
  let : Smooth Z.hom := witnessNewtonStructure_smooth
  have hI := cartierIdealModule_isInvertible I.subschemeι (newtonStrictIdeal_cartier κ δ f hκ ht G hG)
  exact cartierRelaxedPoleModule_isQuasicoherent Z newtonExceptionalIdeal I newtonExceptionalIdeal_isInvertible hI 4

private def relaxedFourChartIso (a : Fin 29) : M.restrict (U a).ι ≅ (N κ δ f G).restrict (U a).ι := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  let : (N κ δ f G).IsQuasicoherent := relaxedFour_quasicoherent κ δ f hκ ht G hG
  exact isoOnOpenOfSections (U a) (newtonRelaxedFourSectionEquiv κ δ f hκ ht G hG (maximalFace a) a le_rfl)

private theorem relaxedFourChartIso_face (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    moduleMapOnOpen (U a) (relaxedFourChartIso κ δ f hκ ht G hG a).hom (openFace S) (openFace_le ha) =
      (newtonRelaxedFourSectionEquiv κ δ f hκ ht G hG S b hb).toLinearMap := by
  let : IsAffine (U a).toScheme := witnessNewtonMaximalOpens_affine a
  let : (N κ δ f G).IsQuasicoherent := relaxedFour_quasicoherent κ δ f hκ ht G hG
  apply isoOnOpenOfSections_restriction (U a) (openFace_le ha) _ _ (relaxedFour_span_restriction S a ha)
  exact newtonRelaxedFourSectionEquiv_restrict κ δ f hκ ht G hG ha a b le_rfl hb

private theorem relaxedFourChartIso_agree (a b : Fin 29) (W : X.Opens)
    (hW : W = openFace (faceInter (maximalFace a) (maximalFace b))) (ha : W ≤ U a) (hb : W ≤ U b) :
    moduleMapOnOpen (U a) (relaxedFourChartIso κ δ f hκ ht G hG a).hom W ha =
      moduleMapOnOpen (U b) (relaxedFourChartIso κ δ f hκ ht G hG b).hom W hb := by
  subst W
  let S := faceInter (maximalFace a) (maximalFace b)
  let ha' : S ≤ maximalFace a := faceInter_le_left _ _
  let hb' : S ≤ maximalFace b := faceInter_le_right _ _
  exact (relaxedFourChartIso_face κ δ f hκ ht G hG S a b ha' hb').trans
    (relaxedFourChartIso_face κ δ f hκ ht G hG S b b hb' hb').symm

def newtonRelaxedFourModuleIso : M ≅ N κ δ f G :=
  glueIsoOfAffineOverlapValues U (fun x => Opens.mem_iSup.mp (witnessNewtonMaximalOpens_cover.symm ▸
    (show x ∈ (⊤ : X.Opens) from trivial)))
    (fun a b => by rw [witnessNewtonMaximalOpens_inter]; exact isAffineOpen_opensRange _)
    (fun _ _ => inferInstance) (relaxedFourChartIso κ δ f hκ ht G hG)
    (fun a b => relaxedFourChartIso_agree κ δ f hκ ht G hG a b _ (witnessNewtonMaximalOpens_inter a b)
      inf_le_left inf_le_right)

include hκ ht hG in
theorem newtonRelaxedFour_H1_zero : schemeHZero (N κ δ f G) 1 := by
  let H := SheafOfModules.toSheaf X.ringCatSheaf ⋙ Sheaf.functorH (Opens.grothendieckTopology X) 1
  let K := fun i => H.obj (newtonShiftedFourCoefficient i)
  have z : IsZero (∏ᶜ K) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Pi.hom_ext
    intro i
    have h : IsZero (K i) := by
      change schemeHZero (RayHeight.witnessToricCoefficientModule
        (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex i)) 1)) 1
      rw [shiftedHeight_eq_simple]
      exact witnessToricSimplePoleCoefficient_H1_zero i
    exact h.eq_of_tgt _ _
  exact z.of_iso ((H.mapIso (newtonRelaxedFourModuleIso κ δ f hκ ht G hG)).symm ≪≫
    PreservesProduct.iso H newtonShiftedFourCoefficient)

variable {T Y : Scheme.{0}} [IsAffine T] {a : Y ⟶ witnessNewtonScheme} {b : Y ⟶ T}
  {g : T ⟶ ambientNewtonSpace} [Flat g]

include hκ ht hG in
theorem newtonRelaxedFour_flat_H1_zero (H : IsPullback a b witnessNewtonToAmbient g) :
    schemeHZero ((Scheme.Modules.pullback a).obj (N κ δ f G)) 1 := by
  let : IsAffine ambientNewtonSpace := by unfold ambientNewtonSpace; infer_instance
  let : QuasiCompact witnessNewtonToAmbient := inferInstance
  have h : IsCompact (Set.univ : Set X) := by
    simpa using QuasiCompact.isCompact_preimage (f := witnessNewtonToAmbient)
      (Set.univ : Set ambientNewtonSpace) isOpen_univ isCompact_univ
  let : CompactSpace X := ⟨h⟩
  let : (N κ δ f G).IsQuasicoherent := relaxedFour_quasicoherent κ δ f hκ ht G hG
  exact affineSchemeCohomology_isZero_after_flat H _ 1 (newtonRelaxedFour_H1_zero κ δ f hκ ht G hG)

open CubicAlgebraicAmbient CubicAlgebraicFormsModel Mumford.CubicPlaneConfiguration
open MumfordUpstream.AffineCoverDirectImageComparison

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev model := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev S₀ := (model h₀ h₁ hA hdet D hD).globalModel
private abbrev π := (model h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD

theorem witnessRelaxedSimpleFour_R1_zero
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat (π h₀ h₁ hA hdet D hD).base).rightDerived 1).obj
      ((SheafOfModules.toSheaf (S₀ h₀ h₁ hA hdet D hD).ringCatSheaf).obj (L h₀ h₁ hA hdet D hD))) := by
  let L₀ := L h₀ h₁ hA hdet D hD
  let π₀ := π h₀ h₁ hA hdet D hD
  let J (i : Fin 2) := newtonRelaxedSimpleFour (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D i)
  choose c hc using witnessRelaxedSimpleFour_comparisonCharts h₀ h₁ hA hdet D hD hForm
  let : IsIso (π₀ ∣_ witnessModelOutside) :=
    witnessCompactModification_isIso_outside h₀ h₁ hA hdet D hD
  let : L₀.IsQuasicoherent := witnessRelaxedSimpleFour_isQuasicoherent h₀ h₁ hA hdet D hD hForm
  let : cubicAmbientScheme.IsSeparated := ⟨by
    let : IsProper cubicAmbientToComplex :=
      (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
    rw [← terminal.comp_from cubicAmbientToComplex]
    infer_instance⟩
  let : (S₀ h₀ h₁ hA hdet D hD).IsSeparated := ⟨by
    rw [← terminal.comp_from π₀]
    infer_instance⟩
  apply higherDirectImage_isZero_of_comparisonCover_family L₀ 0 J c witnessModelOutside
  · intro x
    by_cases hx : x ∈ witnessCompactPoints
    · obtain ⟨i,rfl⟩ := hx
      exact Or.inr ⟨i,hc i⟩
    · exact Or.inl hx
  · intro i T Y hT g hg a ρ H
    obtain ⟨κ,δ,f,G,hκ,ht,hG,hEq⟩ := hForm i
    change schemeHZero ((Scheme.Modules.pullback a).obj
      (newtonRelaxedSimpleFour (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D i))) 1
    rw [hEq]
    exact newtonRelaxedFour_flat_H1_zero κ δ f hκ ht G hG H

#print axioms newtonRelaxedFourModuleIso
#print axioms newtonRelaxedFour_flat_H1_zero
#print axioms witnessRelaxedSimpleFour_R1_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
