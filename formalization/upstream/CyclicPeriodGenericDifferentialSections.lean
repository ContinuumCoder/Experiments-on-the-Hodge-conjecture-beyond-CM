import MumfordUpstream.CyclicEisensteinChartRawDifferentials
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Restriction of an actual algebraic one-form to the common function field
of the finite and reciprocal charts. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace PeriodFiniteChart

variable {b : CoverType} {p : IncidenceIndex → ℂ} {hp : Function.Injective p}
  (F : PeriodFiniteChart b p hp)

private abbrev Y := compactPeriodOver b p hp
private abbrev X := (Y (b := b) (p := p) (hp := hp)).left

local instance : IsIntegral (compactPeriodOver b p hp).left :=
  compactPeriodCurve_isIntegral b p hp

variable [Fact (Irreducible (coverPolynomial b p))]

theorem actualGeneric_closedPoint :
    compactPeriodGenericPoint b p hp (IsLocalRing.closedPoint (CurveField b p)) =
      genericPoint (X (b := b) (p := p) (hp := hp)) := by
  rw [compactPeriodGenericPoint, Scheme.Hom.comp_apply, Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint
    (X := compactPeriodCurve b p hp) (x := genericPoint (compactPeriodCurve b p hp))

theorem actualGeneric_over :
    compactPeriodGenericPoint b p hp ≫ (Y (b := b) (p := p) (hp := hp)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p))) := by
  change compactPeriodGenericPoint b p hp ≫ compactPeriodStructureMap b p hp = _
  let F := periodFiniteChart b p hp
  have h := F.inclusion.w
  change F.inclusion.left ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F.algebra)) at h
  rw [← F.generic_spec, Category.assoc, h, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : ℂ →+* CurveField b p => Spec.map (CommRingCat.ofHom f))
    F.generic.comp_algebraMap

theorem actualGeneric_preimage
    {U : (X (b := b) (p := p) (hp := hp)).Opens}
    (hU : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ U) :
    ⊤ ≤ (compactPeriodGenericPoint b p hp) ⁻¹ᵁ U :=
  (Scheme.preimage_eq_top_of_closedPoint_mem (compactPeriodGenericPoint b p hp)
    ((actualGeneric_closedPoint (b := b) (p := p) (hp := hp)) ▸ hU)).ge

def genericSections {U : (X (b := b) (p := p) (hp := hp)).Opens}
    (hU : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ U) :
    (sectionAlgebras ℂ (Y (b := b) (p := p) (hp := hp))).obj (op U) ⟶
      CommAlgCat.of ℂ (CurveField b p) :=
  CommAlgCat.ofHom
    { toRingHom := ((compactPeriodGenericPoint b p hp).appLE U ⊤ (actualGeneric_preimage hU) ≫
        (Scheme.ΓSpecIso (.of (CurveField b p))).hom).hom
      commutes' := by
        intro c
        let g := compactPeriodGenericPoint b p hp
        let y := Y (b := b) (p := p) (hp := hp)
        let e := Scheme.ΓSpecIso (.of (CurveField b p))
        have h := g.appLE_comp_appLE y.hom ⊤ U ⊤ (by simp) (actualGeneric_preimage hU)
        have he := congrArg (fun f => (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f ≫ e.hom) h
        change _ = _ at he
        have hg : g ≫ y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p))) :=
          actualGeneric_over (b := b) (p := p) (hp := hp)
        rw [hg] at he
        have htop : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p)))).appLE
            ⊤ ⊤ (by simp) = (Spec.map
              (CommRingCat.ofHom (algebraMap ℂ (CurveField b p)))).appTop := by
          simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        simp only [htop, Category.assoc] at he
        have hR : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p)))).appTop ≫ e.hom =
            CommRingCat.ofHom (algebraMap ℂ (CurveField b p)) := by
          change (Scheme.ΓSpecIso (.of ℂ)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p)))).appTop ≫
              (Scheme.ΓSpecIso (.of (CurveField b p))).hom = _
          rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        change
          ((g.appLE U ⊤ (actualGeneric_preimage hU) ≫ e.hom).hom)
            (sectionBaseMap ℂ y U c) = algebraMap ℂ (CurveField b p) c
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (he.trans hR)) c }

theorem genericSections_natural {U W : (X (b := b) (p := p) (hp := hp)).Opens}
    (i : W ⟶ U) (hW : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ W) :
    (sectionAlgebras ℂ (Y (b := b) (p := p) (hp := hp))).map i.op ≫ genericSections hW =
      genericSections (i.le hW) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of (CurveField b p))).hom)
      ((compactPeriodGenericPoint b p hp).map_appLE (actualGeneric_preimage hW) i.op))) a

private theorem genericSections_spec {U : (X (b := b) (p := p) (hp := hp)).Opens}
    (hU : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ U) (hA : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (genericSections hU).hom.toRingHom) ≫ hA.fromSpec =
      compactPeriodGenericPoint b p hp := by
  let R := CommRingCat.of (CurveField b p)
  let e := Scheme.ΓSpecIso R
  let g := compactPeriodGenericPoint b p hp
  have htop : (isAffineOpen_top (Spec R)).fromSpec = Spec.map e.inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hs := hA.SpecMap_appLE_fromSpec g (isAffineOpen_top (Spec R)) (actualGeneric_preimage hU)
  change Spec.map (g.appLE U ⊤ (actualGeneric_preimage hU) ≫ e.hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, hs, htop, ← Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem genericSections_overlap :
    (genericSections F.generic_mem_overlap).hom = F.overlapGeneric := by
  let j := F.overlapInclusion.left
  let : IsOpenImmersion j := F.overlap_affine.isOpenImmersion_fromSpec
  have h : Spec.map (CommRingCat.ofHom (genericSections F.generic_mem_overlap).hom.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom F.overlapGeneric.toRingHom) ≫ j := by
    exact (genericSections_spec F.generic_mem_overlap F.overlap_affine).trans
      F.overlapGeneric_spec.symm
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp h))
  exact AlgHom.ext fun x => RingHom.congr_fun he x

/-- Two raw sections inducing the same section of the one-form sheaf at
an open containing the generic point have the same meromorphic form. -/
private theorem genericForms_eq_of_native_eq
    {U : (X (b := b) (p := p) (hp := hp)).Opens}
    (hU : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ U)
    (a c : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf
      (Y (b := b) (p := p) (hp := hp)) 1).obj (op U))
    (h : nativeExteriorSection (Y (b := b) (p := p) (hp := hp)) 1 U a =
      nativeExteriorSection (Y (b := b) (p := p) (hp := hp)) 1 U c) :
    formsMap (genericSections hU) 1 a = formsMap (genericSections hU) 1 c := by
  let Z := Y (b := b) (p := p) (hp := hp)
  let J := Opens.grothendieckTopology Z.left
  let R := Z.left.ringCatSheaf
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf Z 1
  let η := ((PresheafOfModules.sheafificationAdjunction.{0} (R := R) (𝟙 R.obj)).unit.app P)
  let τ := (PresheafOfModules.toPresheaf R.obj).map η
  have : Presheaf.IsLocallyInjective J τ := by
    change Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf)
    infer_instance
  have hτ : τ.app (op U) a = τ.app (op U) c := h
  obtain ⟨W,i,hi,hW⟩ := (Presheaf.equalizerSieve_mem J τ a c hτ)
    (genericPoint (X (b := b) (p := p) (hp := hp))) hU
  change formsMap ((sectionAlgebras ℂ Z).map i.op) 1 a =
    formsMap ((sectionAlgebras ℂ Z).map i.op) 1 c at hi
  have he := congrArg (formsMap (genericSections hW) 1) hi
  rw [← formsMap_comp, ← formsMap_comp, genericSections_natural] at he
  exact he

/-- Equality of the two sheaf sections over the actual intersection implies
equality of their raw meromorphic restrictions, without a frame on the overlap. -/
theorem overlapForms_eq_at_generic
    (a c : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf
      (Y (b := b) (p := p) (hp := hp)) 1).obj (op F.overlap))
    (h : nativeExteriorSection (Y (b := b) (p := p) (hp := hp)) 1 F.overlap a =
      nativeExteriorSection (Y (b := b) (p := p) (hp := hp)) 1 F.overlap c) :
    formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 a =
      formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 c := by
  have he := genericForms_eq_of_native_eq F.generic_mem_overlap a c h
  have hh : genericSections F.generic_mem_overlap = CommAlgCat.ofHom F.overlapGeneric := by
    apply CommAlgCat.hom_ext
    exact genericSections_overlap F
  simpa only [hh] using he

#print axioms overlapForms_eq_at_generic

end PeriodFiniteChart

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- A global algebraic one-form on the compact period curve has regular
representatives on both literal affine charts with the same meromorphic form. -/
theorem periodGlobalOneForm_has_common_meromorphicRepresentative
    (s : Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1, ⊤)) :
    let F := periodFiniteChart b p hp
    let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1
    letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    ∃ (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]),
      (∀ i, M.presheaf.map (homOfLE (le_top : F.firstDifferentialOpen i ≤ ⊤)).op s =
        F.localFormPair ω η i) ∧
      kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η := by
  let F := periodFiniteChart b p hp
  let X := compactPeriodOver b p hp
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let sChart (i : Bool) :=
    M.presheaf.map (homOfLE (le_top : F.firstDifferentialOpen i ≤ ⊤)).op s
  have hS (i : Bool) : Function.Surjective (fun ω : Ω[F.sectionAlgebra i⁄ℂ] =>
      nativeExteriorSection X 1 (F.firstDifferentialOpen i) (periodChartOneForm b p hp i ω)) := by
    cases b
    · exact gaussianChartNativeOneForm_has_kaehlerRepresentative p hp i
    · exact eisensteinChartNativeOneForm_has_kaehlerRepresentative p hp i
  obtain ⟨a, ha⟩ := hS false (sChart false)
  obtain ⟨c, hc⟩ := hS true (sChart true)
  obtain ⟨ω,η,hω,hη⟩ := F.localDifferentialPair_surjective a c
  have hCharts (i : Bool) : sChart i = F.localFormPair ω η i := by
    rw [F.localFormPair_eq_nativeExteriorSection]
    cases i
    · rw [hω]
      exact ha.symm
    · rw [hη]
      exact hc.symm
  have hOverlap (i : Bool) : M.presheaf.map (homOfLE (F.overlap_le_chart i)).op
      (sChart i) = M.presheaf.map (homOfLE (le_top : F.overlap ≤ ⊤)).op s := by
    unfold sChart
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hO (i : Bool) : nativeExteriorSection X 1 F.overlap (F.overlapRawForm ω η i) =
      M.presheaf.map (homOfLE (le_top : F.overlap ≤ ⊤)).op s := by
    rw [← F.localForm_restrict, ← hCharts i]
    exact hOverlap i
  refine ⟨ω,η,hCharts,F.overlapRawForms_eq_implies_meromorphic_eq ω η ?_⟩
  exact F.overlapForms_eq_at_generic _ _ ((hO false).trans (hO true).symm)

#print axioms periodGlobalOneForm_has_common_meromorphicRepresentative

/-- The meromorphic form obtained from the finite representative of an
actual global section of the one-form sheaf. -/
def periodGlobalOneForm_meromorphic
    (s : Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1, ⊤)) :=
  kaehlerChartPullback (periodFiniteChart b p hp).generic
    (periodGlobalOneForm_has_common_meromorphicRepresentative b p hp s).choose

/-- The meromorphic image determines the global one-form, since both literal
chart pullbacks are injective and the charts cover the normalization. -/
theorem periodGlobalOneForm_meromorphic_injective :
    Function.Injective (periodGlobalOneForm_meromorphic b p hp) := by
  let F := periodFiniteChart b p hp
  let X := compactPeriodOver b p hp
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  have hFin : Function.Injective (kaehlerChartPullback F.generic) := by
    cases b
    · exact gaussianFiniteDifferential_toField_injective p hp
    · exact eisensteinFiniteDifferential_toField_injective p hp
  let N : TopCat.Sheaf AddCommGrpCat (TopCat.of X.left) :=
    (SheafOfModules.toSheaf X.left.ringCatSheaf).obj M
  have hcover : (⊤ : X.left.Opens) ≤ ⨆ i : Bool, F.firstDifferentialOpen i := by
    intro x _
    obtain ⟨i,hi⟩ := F.firstDifferentialOpen_covers x
    exact (le_iSup F.firstDifferentialOpen i) hi
  intro s t h
  let hs := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp s
  let ht := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp t
  have hω : hs.choose = ht.choose := hFin h
  have hη : hs.choose_spec.choose = ht.choose_spec.choose :=
    reciprocalOpenDifferential_toField_injective b p
      (hs.choose_spec.choose_spec.2.symm.trans
        (h.trans ht.choose_spec.choose_spec.2))
  apply N.eq_of_locally_eq' (fun i : Bool => F.firstDifferentialOpen i)
    ⊤ (fun _ => homOfLE le_top) hcover
  intro i
  change M.presheaf.map (homOfLE (le_top : F.firstDifferentialOpen i ≤ ⊤)).op s =
    M.presheaf.map (homOfLE (le_top : F.firstDifferentialOpen i ≤ ⊤)).op t
  exact (hs.choose_spec.choose_spec.1 i).trans
    ((congrArg₂ (fun ω η => F.localFormPair ω η i) hω hη).trans
      (ht.choose_spec.choose_spec.1 i).symm)

#print axioms periodGlobalOneForm_meromorphic_injective

/-- A raw representative on any open containing the generic point gives
the same meromorphic differential as the two original regular charts. -/
theorem periodGlobalOneForm_meromorphic_eq_of_raw
    [Fact (Irreducible (coverPolynomial b p))]
    (s : Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1, ⊤))
    {U : (compactPeriodCurve b p hp).Opens}
    (hU : genericPoint (compactPeriodCurve b p hp) ∈ U)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (compactPeriodOver b p hp) 1).obj (op U))
    (ha : nativeExteriorSection (compactPeriodOver b p hp) 1 U a =
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
        (homOfLE (le_top : U ≤ ⊤)).op s) :
    (exteriorPower.oneEquiv (CurveField b p) Ω[CurveField b p⁄ℂ])
      (formsMap (PeriodFiniteChart.genericSections (hp := hp) hU) 1 a) =
      periodGlobalOneForm_meromorphic b p hp s := by
  let X := compactPeriodOver b p hp
  let F := periodFiniteChart b p hp
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf X 1
  let W := U ⊓ F.overlap
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ F.overlap := homOfLE inf_le_right
  have hW : genericPoint (compactPeriodCurve b p hp) ∈ W := ⟨hU, F.generic_mem_overlap⟩
  let H := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp s
  let ω := H.choose
  let η := H.choose_spec.choose
  let v := F.overlapRawForm ω η false
  have hv : nativeExteriorSection X 1 F.overlap v =
      M.presheaf.map (homOfLE (le_top : F.overlap ≤ ⊤)).op s := by
    rw [← F.localForm_restrict, ← H.choose_spec.choose_spec.1 false,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have he : nativeExteriorSection X 1 W (P.map i.op a) =
      nativeExteriorSection X 1 W (P.map j.op v) := by
    rw [← nativeExteriorSection_restrict X 1 i.le, ← nativeExteriorSection_restrict X 1 j.le,
      ha, hv, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  have e := PeriodFiniteChart.genericForms_eq_of_native_eq (hp := hp) hW _ _ he
  change formsMap (PeriodFiniteChart.genericSections (hp := hp) hW) 1
      (formsMap ((sectionAlgebras ℂ X).map i.op) 1 a) =
    formsMap (PeriodFiniteChart.genericSections (hp := hp) hW) 1
      (formsMap ((sectionAlgebras ℂ X).map j.op) 1 v) at e
  rw [← formsMap_comp, ← formsMap_comp,
    PeriodFiniteChart.genericSections_natural, PeriodFiniteChart.genericSections_natural] at e
  have hGen : PeriodFiniteChart.genericSections (hp := hp) F.generic_mem_overlap =
      CommAlgCat.ofHom F.overlapGeneric := by
    apply CommAlgCat.hom_ext
    exact PeriodFiniteChart.genericSections_overlap F
  rw [hGen] at e
  exact (congrArg (exteriorPower.oneEquiv _ _) e).trans (F.overlapRawForm_finite_meromorphic ω η)

#print axioms periodGlobalOneForm_meromorphic_eq_of_raw

end

end MumfordUpstream.CyclicPeriodCompactCurve
