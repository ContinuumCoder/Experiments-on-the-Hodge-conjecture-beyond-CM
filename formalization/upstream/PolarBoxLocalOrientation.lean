import MumfordUpstream.TransverseWallOrientationCup
import MumfordUpstream.CyclicPeriodBranchDiskOrientation

/-! Ordered real coordinates in a complex polar chart. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartLocalAction.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalTopHomology.Cycles
open OAI.AlgebraicTopology.LocalHomology
open OAI.LinearAlgebra.Foundations.ComplexOrientation.Complex (piCoordCLE piBasisOneI)
open TransverseSquareOrientation

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

/-- The two consecutive coordinates of the real orientation model. -/
def planeCoordinates : RealPlane ≃ₜ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv x := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd

@[simp]
theorem planeCoordinates_zero : planeCoordinates 0 = 0 := rfl

@[simp]
theorem planeCoordinates_symm_zero : planeCoordinates.symm 0 = 0 :=
  planeCoordinates.symm_apply_eq.mpr planeCoordinates_zero.symm

private abbrev C := TopCat.of (Fin 1 → ℂ)
private abbrev evalComplex : (Fin 1 → ℂ) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

private theorem complexRealHomeomorph_one (z : Fin 1 → ℂ) :
    planeCoordinates (ComplexClass.Singular.complexRealHomeomorph 1 z) =
      Complex.equivRealProdCLM (evalComplex z) := by
  apply Prod.ext
  · change (piCoordCLE 1 z) 0 = (z 0).re
    rw [piCoordCLE]
    change (piBasisOneI 1).repr z 0 = _
    rw [piBasisOneI, Module.Basis.repr_reindex]
    change (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (Fin 1))).repr z
      (finProdFinEquiv.symm (0 : Fin (1*2))) = _
    have h : finProdFinEquiv.symm (0 : Fin (1 * 2)) = ((0 : Fin 1), (0 : Fin 2)) := rfl
    rw [h, Module.Basis.smulTower'_repr_mk, Pi.basisFun_repr, Complex.coe_basisOneI_repr]
    rfl
  · change (piCoordCLE 1 z) 1 = (z 0).im
    rw [piCoordCLE]
    change (piBasisOneI 1).repr z 1 = _
    rw [piBasisOneI, Module.Basis.repr_reindex]
    change (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (Fin 1))).repr z
      (finProdFinEquiv.symm (1 : Fin (1*2))) = _
    have h : finProdFinEquiv.symm (1 : Fin (1 * 2)) = ((0 : Fin 1), (1 : Fin 2)) := rfl
    rw [h, Module.Basis.smulTower'_repr_mk, Pi.basisFun_repr, Complex.coe_basisOneI_repr]
    rfl

private abbrev H : C ≃ₜ E := ComplexClass.Singular.complexRealHomeomorph 1

private theorem H_symm_zero : H.symm 0 = 0 :=
  (piCoordCLE 1).symm.map_zero

private theorem standardLocalClass_to_complex :
    (openPartialLocalHomologyIsoTo (X := E) (Y := C) H.symm.toOpenPartialHomeomorph 0 0
      (Set.mem_univ _) H_symm_zero 2).hom
      (FundamentalClass.Singular.standardLocalClass ℤ 2) =
    ComplexClass.Singular.standardComplexLocalClass ℤ 1 := by
  let f : E ⟶ C := TopCat.ofHom ⟨H.symm,H.symm.continuous⟩
  rw [openPartialLocalHomologyIsoTo_eq_map _ f H.symm.injective _ _ _ _
    H_symm_zero (fun _ _ => rfl)]
  rfl

/-- An arbitrary complex-linear parametrization of the model complex
line induces exactly the ordered real coordinates at the level of germs. -/
theorem complexPolarCoordinate_factor (e : (Fin 1 → ℂ) ≃L[ℂ] ℂ) :
    (planeCoordinates.trans (Complex.equivRealProdCLM.symm.toHomeomorph.trans
      e.symm.toHomeomorph)) =
    H.symm.trans (evalComplex.trans e.symm).toHomeomorph := by
  apply Homeomorph.ext
  intro z
  change e.symm (Complex.equivRealProdCLM.symm (planeCoordinates z)) =
    e.symm (evalComplex (H.symm z))
  refine congrArg e.symm (Complex.equivRealProdCLM.injective ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply, ← complexRealHomeomorph_one]
  exact congrArg planeCoordinates (H.apply_symm_apply z).symm

/-- One fixed nonzero multiple of the intrinsic orientation is carried
by the ordered real model in every canonically oriented complex chart. -/
theorem exists_polarBox_standardLocalClass_transport :
    ∃ n : ℤ, n ≠ 0 ∧
      ∀ (Y : TopCat.{0}) [T1Space Y] (y : Y) (e : (Fin 1 → ℂ) ≃L[ℂ] ℂ)
        (P : OpenPartialHomeomorph C Y) (hP₀ : 0 ∈ P.source) (hP : P 0 = y)
        (o : localSingularHomology Y y 2),
        (openPartialLocalHomologyIsoTo P 0 y hP₀ hP 2).hom
            ((complexNormalTopLocalHomologyEquiv 1).symm 1) = o →
        let F := (Complex.equivRealProdCLM.symm.toHomeomorph.trans
          e.symm.toHomeomorph).toOpenPartialHomeomorph.trans P
        let F' := planeCoordinates.toOpenPartialHomeomorph.trans F
        ∀ (hF₀ : 0 ∈ F'.source) (hF : F' 0 = y),
        (openPartialLocalHomologyIsoTo (X := E) F' 0 y hF₀ hF 2).hom
            (FundamentalClass.Singular.standardLocalClass ℤ 2) = n • o := by
  obtain ⟨n,hn,hStandard⟩ := exists_complexStandardLocalClass_eq_integer_smul
  refine ⟨n,hn,?_⟩
  intro Y hY y e P hP₀ hP o hOrientation F F' hF₀ hF
  let L := evalComplex.trans e.symm
  let T := L.toHomeomorph.toOpenPartialHomeomorph
  have hT₀ : (0 : C) ∈ T.source := Set.mem_univ _
  have hT : T 0 = 0 := L.map_zero
  have hD : HasFDerivAt T (L.restrictScalars ℝ : C →L[ℝ] C) 0 :=
    (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt
  have hTId := complexDifferentiableLocalHomologyIsoTo_eq_id T hT₀ hT L hD
  have hF'Eq : F' = (H.symm.toOpenPartialHomeomorph.trans T).trans P := by
    dsimp only [F',F]
    rw [← OpenPartialHomeomorph.trans_assoc, ← Homeomorph.trans_toOpenPartialHomeomorph,
      complexPolarCoordinate_factor, Homeomorph.trans_toOpenPartialHomeomorph]
  have hFirst := openPartialLocalHomologyIsoTo_comp (X := E) (Y := C) (Z := C)
    H.symm.toOpenPartialHomeomorph T 0 0 0 (Set.mem_univ _) hT₀ H_symm_zero hT 2
  have hSecond := openPartialLocalHomologyIsoTo_comp (X := E) (Y := C) (Z := Y)
    (H.symm.toOpenPartialHomeomorph.trans T) P 0 0 y
    ⟨Set.mem_univ _,by change H.symm 0 ∈ T.source; rw [H_symm_zero]; exact hT₀⟩ hP₀
    (by change T (H.symm 0) = 0; rw [H_symm_zero,hT]) hP 2
  have hTarget₀ : (0 : E) ∈ ((H.symm.toOpenPartialHomeomorph.trans T).trans P).source :=
    hF'Eq ▸ hF₀
  have hTarget : ((H.symm.toOpenPartialHomeomorph.trans T).trans P) 0 = y :=
    hF'Eq ▸ hF
  have hMap := openPartialLocalHomologyIsoTo_congr
    (X := E) (Y := Y) hF'Eq 0 y hF₀ hTarget₀ hF hTarget 2
  have hEq :
      (openPartialLocalHomologyIsoTo (X := E) F' 0 y hF₀ hF 2).hom =
      (openPartialLocalHomologyIsoTo (X := E) (Y := C)
        H.symm.toOpenPartialHomeomorph 0 0 (Set.mem_univ _) H_symm_zero 2).hom ≫
      (openPartialLocalHomologyIsoTo P 0 y hP₀ hP 2).hom := by
    rw [hTId,Category.comp_id] at hFirst
    rw [hMap,← hSecond,← hFirst]
  rw [hEq,ConcreteCategory.comp_apply,standardLocalClass_to_complex,hStandard,map_zsmul,hOrientation]

/-- The fixed integral normalization of the ordered real plane. -/
def polarBoxOrientationScale : ℤ := Classical.choose exists_polarBox_standardLocalClass_transport

theorem polarBoxOrientationScale_ne_zero : polarBoxOrientationScale ≠ 0 :=
  (Classical.choose_spec exists_polarBox_standardLocalClass_transport).1

def polarBox_standardLocalClass_transport :=
  (Classical.choose_spec exists_polarBox_standardLocalClass_transport).2

theorem polarBox_standardLocalClass_transport_dim
    (d : ℕ) (hd : d = 1) (Y : TopCat.{0}) [T1Space Y]
    (y : Y) (e : (Fin d → ℂ) ≃L[ℂ] ℂ)
    (P : OpenPartialHomeomorph (Fin d → ℂ) Y) (hP₀ : 0 ∈ P.source) (hP : P 0 = y)
    (o : localSingularHomology Y y (2*d))
    (hOrient : (openPartialLocalHomologyIsoTo (X := TopCat.of (Fin d → ℂ))
      P 0 y hP₀ hP (2*d)).hom ((complexNormalTopLocalHomologyEquiv d).symm 1) = o) :
    let F := (Complex.equivRealProdCLM.symm.toHomeomorph.trans
      e.symm.toHomeomorph).toOpenPartialHomeomorph.trans P
    let F' := planeCoordinates.toOpenPartialHomeomorph.trans F
    ∀ (hF₀ : 0 ∈ F'.source) (hF : F' 0 = y),
    (openPartialLocalHomologyIsoTo (X := E) F' 0 y hF₀ hF 2).hom
      (FundamentalClass.Singular.standardLocalClass ℤ 2) =
        polarBoxOrientationScale • cast (congrArg (fun k => ↥(localSingularHomology Y y k))
          (congrArg (2 * ·) hd)) o := by
  subst d
  exact polarBox_standardLocalClass_transport Y y e P hP₀ hP o hOrient

/-- Pulling back to the real coordinates of any open part of the chart
identifies its local class with the same model class up to the same
multiple. The comparison uses the actual coordinate map on that open. -/
theorem localClass_pullback_of_chart
    (W X Y : TopCat.{0}) [T1Space X] [T1Space Y]
    (P : OpenPartialHomeomorph X Y) (x : X) (y : Y)
    (hx : x ∈ P.source) (hy : P x = y)
    (j : W ⟶ Y) (hj : Function.Injective j) (g : W ⟶ X) (hg : Function.Injective g)
    (w : W) (hwj : j w = y) (hwg : g w = x)
    (hSource : ∀ z : W, g z ∈ P.source) (hEq : ∀ z : W, P (g z) = j z)
    (oX : localSingularHomology X x 2) (oY : localSingularHomology Y y 2)
    (oW : localSingularHomology W w 2) (n : ℤ)
    (hOrient : (openPartialLocalHomologyIsoTo P x y hx hy 2).hom oX = n • oY)
    (hInc : injectiveLocalHomologyMapTo j hj w y hwj 2 oW = oY) :
    oX = n • injectiveLocalHomologyMapTo g hg w x hwg 2 oW := by
  let G : W ⟶ TopCat.of P.source := TopCat.ofHom ⟨fun z => ⟨g z,hSource z⟩,
    g.hom.continuous.subtype_mk _⟩
  have hG : Function.Injective G := fun _ _ hz => hg (congrArg Subtype.val hz)
  have hGw : G w = (⟨x,hx⟩ : P.source) := Subtype.ext hwg
  let I := openPartialLocalHomologyIsoTo P x y hx hy 2
  have hFactor :
      injectiveLocalHomologyMapTo g hg w x hwg 2 ≫ I.hom =
        injectiveLocalHomologyMapTo j hj w y hwj 2 := by
    have h₁ := injectiveLocalHomologyMapTo_comp G (subspaceInclusion X P.source) hG
      Subtype.val_injective w ⟨x,hx⟩ x hGw rfl 2
    have h₂ := injectiveLocalHomologyMapTo_comp G (openPartialSourceMap P) hG
      (openPartialSourceMap_injective P) w ⟨x,hx⟩ y hGw hy 2
    have hMap : G ≫ openPartialSourceMap P = j := by ext z; exact hEq z
    change injectiveLocalHomologyMapTo G hG w ⟨x,hx⟩ hGw 2 ≫
      HomologicalComplex.homologyMap
        (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalExcision.Cycles.localExcisionChainMap
          X P.source x hx) 2 = injectiveLocalHomologyMapTo g hg w x hwg 2 at h₁
    rw [← h₁,Category.assoc,openPartialLocalHomologyIsoTo_source]
    exact h₂.trans (relativeSingularHomologyMap_congr hMap _ _ 2)
  apply I.toLinearEquiv.injective
  change I.hom oX = I.hom (n • injectiveLocalHomologyMapTo g hg w x hwg 2 oW)
  rw [hOrient,map_zsmul,← ConcreteCategory.comp_apply,hFactor,hInc]

#print axioms complexPolarCoordinate_factor
#print axioms exists_polarBox_standardLocalClass_transport
#print axioms localClass_pullback_of_chart

end

end MumfordUpstream
