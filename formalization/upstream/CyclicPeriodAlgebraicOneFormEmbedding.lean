import MumfordUpstream.CyclicPeriodGlobalDeckDifferential

/-! The complex-linear function-field embedding for the pinned algebraic
de Rham one-form sheaf. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.AlgebraicOneFormPullback MumfordUpstream.CubicProjectiveExteriorSections
open scoped KaehlerDifferential

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => compactPeriodOver b p hp
local notation "S" => (Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X 1
local notation "M" => Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp

abbrev AlgebraicPeriodOneForms := (S).obj.obj (op ⊤)

private def exterior (s : AlgebraicPeriodOneForms b p hp) : Γ(M, ⊤) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1).inv.hom.app (op ⊤) s

private theorem exterior_readback (s : AlgebraicPeriodOneForms b p hp) :
    (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1).hom.hom.app (op ⊤)
      (exterior b p hp s) = s := by
  let e := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  exact congrArg (fun k => k.hom.app (op ⊤) s) e.inv_hom_id

private def meromorphic (s : AlgebraicPeriodOneForms b p hp) : CurveDifferential b p :=
  haveI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  periodGlobalOneForm_meromorphic b p hp (exterior b p hp s)

private theorem rawExterior_iff {U : (X).left.Opens} (s : AlgebraicPeriodOneForms b p hp)
    (a : (formsPresheaf ℂ X 1).obj (op U)) :
    rawExteriorSection X U a = (S).obj.map (homOfLE (le_top : U ≤ ⊤)).op s ↔
      nativeExteriorSection X 1 U a = (M).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (exterior b p hp s) := by
  let e := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  have hN : e.hom.hom.app (op U) (nativeExteriorSection X 1 U a) = rawExteriorSection X U a :=
    rawExteriorSection_eq X U a
  have hI : e.hom.hom.app (op ⊤) (exterior b p hp s) = s :=
    exterior_readback b p hp s
  have hR : e.hom.hom.app (op U) ((M).presheaf.map i (exterior b p hp s)) =
      (S).obj.map i (e.hom.hom.app (op ⊤) (exterior b p hp s)) :=
    ConcreteCategory.congr_hom (e.hom.hom.naturality i) (exterior b p hp s)
  rw [hI] at hR
  rw [← hN, ← hR]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op U))).injective.eq_iff

variable [Fact (Irreducible (coverPolynomial b p))]

private def rawMeromorphic {U : (X).left.Opens} (hU : genericPoint (X).left ∈ U) :
    (formsPresheaf ℂ X 1).obj (op U) →ₗ[ℂ] CurveDifferential b p :=
  ((exteriorPower.oneEquiv (CurveField b p) Ω[CurveField b p⁄ℂ]).toLinearMap.restrictScalars ℂ).comp
    (formsMap (PeriodFiniteChart.genericSections (hp := hp) hU) 1)

private theorem meromorphic_eq_raw {U : (X).left.Opens} (hU : genericPoint (X).left ∈ U)
    (s : AlgebraicPeriodOneForms b p hp) (a : (formsPresheaf ℂ X 1).obj (op U))
    (ha : rawExteriorSection X U a = (S).obj.map (homOfLE (le_top : U ≤ ⊤)).op s) :
    rawMeromorphic b p hp hU a = meromorphic b p hp s :=
  periodGlobalOneForm_meromorphic_eq_of_raw b p hp (exterior b p hp s) hU a
    ((rawExterior_iff b p hp s a).mp ha)

omit [Fact (Irreducible (coverPolynomial b p))] in
private theorem exists_overlapRaw (s : AlgebraicPeriodOneForms b p hp) :
    let U := (periodFiniteChart b p hp).overlap
    ∃ a : (formsPresheaf ℂ X 1).obj (op U),
      rawExteriorSection X U a = (S).obj.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  let F := periodFiniteChart b p hp
  let t := exterior b p hp s
  obtain ⟨ω, η, h, _⟩ := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp t
  refine ⟨F.overlapRawForm ω η false, (rawExterior_iff b p hp s _).mpr ?_⟩
  rw [← F.localForm_restrict, ← h false, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The meromorphic image of algebraic de Rham one-forms is complex-linear. -/
def algebraicPeriodOneForms_meromorphic : AlgebraicPeriodOneForms b p hp →ₗ[ℂ] CurveDifferential b p where
  toFun := meromorphic b p hp
  map_add' s t := by
    obtain ⟨a,ha⟩ := exists_overlapRaw b p hp s
    obtain ⟨c,hc⟩ := exists_overlapRaw b p hp t
    let F := periodFiniteChart b p hp
    let U := F.overlap
    let r := (S).obj.map (homOfLE (le_top : U ≤ ⊤)).op
    have h : rawExteriorSection X U (a + c) = r (s + t) := by
      rw [← rawExteriorSectionLinear_apply, map_add, rawExteriorSectionLinear_apply,
        rawExteriorSectionLinear_apply, ha, hc, map_add]
    rw [← meromorphic_eq_raw b p hp F.generic_mem_overlap (s+t) (a+c) h, map_add,
      meromorphic_eq_raw b p hp F.generic_mem_overlap s a ha,
      meromorphic_eq_raw b p hp F.generic_mem_overlap t c hc]
  map_smul' u s := by
    obtain ⟨a,ha⟩ := exists_overlapRaw b p hp s
    let F := periodFiniteChart b p hp
    let U := F.overlap
    let r := (S).obj.map (homOfLE (le_top : U ≤ ⊤)).op
    have h : rawExteriorSection X U (u • a) = r (u • s) := by
      rw [← rawExteriorSectionLinear_apply, map_smul, rawExteriorSectionLinear_apply, ha, map_smul]
    rw [← meromorphic_eq_raw b p hp F.generic_mem_overlap (u • s) (u • a) h, map_smul,
      meromorphic_eq_raw b p hp F.generic_mem_overlap s a ha]
    rfl

theorem algebraicPeriodOneForms_meromorphic_injective :
    Function.Injective (algebraicPeriodOneForms_meromorphic b p hp) :=
  (periodGlobalOneForm_meromorphic_injective b p hp).comp
    (ConcreteCategory.bijective_of_isIso
      ((Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1).inv.hom.app (op ⊤))).injective

/-- The same linear embedding is given by an actual regular expression on
each original affine chart. -/
theorem algebraicPeriodOneForms_meromorphic_has_chartRepresentatives
    (s : AlgebraicPeriodOneForms b p hp) :
    let F := periodFiniteChart b p hp
    ∃ (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]),
      kaehlerChartPullback F.generic ω = algebraicPeriodOneForms_meromorphic b p hp s ∧
      kaehlerChartPullback (reciprocalOpenToField b p) η = algebraicPeriodOneForms_meromorphic b p hp s := by
  let v := exterior b p hp s
  let h := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp v
  exact ⟨h.choose,h.choose_spec.choose,rfl,h.choose_spec.choose_spec.2.symm⟩

/-- A compatible pair on the original charts contributes its literal
function-field differential to the range of global algebraic one-forms. -/
theorem exists_algebraicPeriodOneForms_of_chartPair
    (ω : Ω[(periodFiniteChart b p hp).algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (h : kaehlerChartPullback (periodFiniteChart b p hp).generic ω =
      kaehlerChartPullback (reciprocalOpenToField b p) η) :
    ∃ s : AlgebraicPeriodOneForms b p hp, algebraicPeriodOneForms_meromorphic b p hp s =
      kaehlerChartPullback (periodFiniteChart b p hp).generic ω := by
  let F := periodFiniteChart b p hp
  let U := F.firstDifferentialOpen false
  obtain ⟨u, hu⟩ := F.globalDifferentialPair_exists ω η h
  let v : Γ(M, ⊤) := u.app ⊤ (1 : Γ((X).left, ⊤))
  let e := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  let s : AlgebraicPeriodOneForms b p hp := e.hom.hom.app (op ⊤) v
  have he : exterior b p hp s = v :=
    congrArg (fun k => k.hom.app (op ⊤) v) e.hom_inv_id
  let i : U ⟶ ⊤ := homOfLE le_top
  have hU : (M).presheaf.map i.op v = F.localFormPair ω η false := by
    have h := PresheafOfModules.naturality_apply u.val i.op (1 : Γ((X).left, ⊤))
    change u.app U (((X).left.ringCatSheaf.obj.map i.op).hom 1) = (M).presheaf.map i.op v at h
    rw [map_one] at h
    exact h.symm.trans (hu false)
  have hv : nativeExteriorSection X 1 F.overlap (F.overlapRawForm ω η false) =
      (M).presheaf.map (homOfLE (le_top : F.overlap ≤ ⊤)).op v := by
    rw [← F.localForm_restrict, ← hU, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hGen : PeriodFiniteChart.genericSections (hp := hp) F.generic_mem_overlap =
      CommAlgCat.ofHom F.overlapGeneric := by
    apply CommAlgCat.hom_ext
    exact PeriodFiniteChart.genericSections_overlap F
  have hField := periodGlobalOneForm_meromorphic_eq_of_raw b p hp v F.generic_mem_overlap
    (F.overlapRawForm ω η false) hv
  rw [hGen, F.overlapRawForm_finite_meromorphic] at hField
  refine ⟨s,?_⟩
  change periodGlobalOneForm_meromorphic b p hp (exterior b p hp s) = _
  rw [he]
  exact hField.symm

/-- The complex-linear map is equivariant for the original algebraic
de Rham one-form pullback and the Kummer field action. -/
theorem algebraicPeriodOneForms_meromorphic_deck (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
    (s : AlgebraicPeriodOneForms b p hp) :
    let z := algebraMap ℂ (RatFunc ℂ) ζ
    let hz : z ^ b.coverDegree = 1 := by simp [z, ← map_pow, hζ]
    algebraicPeriodOneForms_meromorphic b p hp
      (pullback (compactPeriodDeckOver b p hp ζ hζ).hom ⊤ s) =
      deckDifferential b p z hz (algebraicPeriodOneForms_meromorphic b p hp s) := by
  let f := (compactPeriodDeckOver b p hp ζ hζ).hom
  let e := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X 1
  have ht : e.hom.hom.app (op ⊤) (exterior b p hp s) = s :=
    exterior_readback b p hp s
  have h : periodGlobalOneForm_deck b p hp ζ hζ (exterior b p hp s) =
      exterior b p hp (pullback f ⊤ s) := by
    change e.inv.hom.app (op ⊤) (pullback f ⊤ (e.hom.hom.app (op ⊤) (exterior b p hp s))) = _
    rw [ht]
    rfl
  dsimp only [algebraicPeriodOneForms_meromorphic, LinearMap.coe_mk, AddHom.coe_mk, meromorphic]
  rw [← h]
  exact periodGlobalOneForm_meromorphic_deck b p hp ζ hζ (exterior b p hp s)

#print axioms algebraicPeriodOneForms_meromorphic_injective
#print axioms algebraicPeriodOneForms_meromorphic_has_chartRepresentatives
#print axioms exists_algebraicPeriodOneForms_of_chartPair
#print axioms algebraicPeriodOneForms_meromorphic_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
