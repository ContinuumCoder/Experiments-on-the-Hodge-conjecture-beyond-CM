import MumfordUpstream.CubicWitnessStrictToRelaxedAwayIso
import MumfordUpstream.CubicWitnessStrictRelaxedComplement
import MumfordUpstream.CartierRegularNumeratorOpenIso
import MumfordUpstream.CartierRegularNumeratorComparison
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! The regular differential and the relaxed differential identify
on the common complement by the ordinary inclusion into the strict log complex. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Sheaf.OpenRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev j := cartierComplementInclusion (Y h₀ h₁ hA hdet D hD) (W h₀ h₁ hA hdet D hD)
private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD
  (hI h₀ h₁ hA hdet D hD hForm)
private abbrev hB := witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev a (q : ℕ) := cartierRegularNumeratorInclusion (Z := Y h₀ h₁ hA hdet D hD) (I := T h₀ h₁ hA hdet D hD)
  (hT h₀ h₁ hA hdet D hD hForm) (hB h₀ h₁ hA hdet D hD hForm) q
private abbrev A := (W h₀ h₁ hA hdet D hD).isOpenEmbedding.sheafPullback Ab
private abbrev S₀ := TopCat.Sheaf Ab (Y h₀ h₁ hA hdet D hD).left
private abbrev R₁ := ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4
private abbrev L₁ := cartierLogDifferentialOnBasis (Z := Y h₀ h₁ hA hdet D hD) (I := T h₀ h₁ hA hdet D hD)
  (hT h₀ h₁ hA hdet D hD hForm) 4 (hB h₀ h₁ hA hdet D hD hForm)

private theorem regularToLog_comm :
    ((F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 4)) ≫ L₁ h₀ h₁ hA hdet D hD hForm =
      R₁ h₀ h₁ hA hdet D hD ≫ ((F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 5)) := by
  let Z := Y h₀ h₁ hA hdet D hD
  let I := T h₀ h₁ hA hdet D hD
  exact (cartierRegularNumeratorInclusion_comm (Z := Z) (I := I) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm) 4).symm

/-- The ordinary two term complex maps into the actual compact
logarithmic residue complex by the regular numerator inclusion. -/
def witnessRegularToCompactLog :
    twoTerm (R₁ h₀ h₁ hA hdet D hD) 5 ⟶ (S h₀ h₁ hA hdet D hD hForm).X₂ := by
  let F₀ := F h₀ h₁ hA hdet D hD
  let m := twoTermHom (f := R₁ h₀ h₁ hA hdet D hD) (g := L₁ h₀ h₁ hA hdet D hD hForm)
    (F₀.map (a h₀ h₁ hA hdet D hD hForm 4)) (F₀.map (a h₀ h₁ hA hdet D hD hForm 5))
    (regularToLog_comm h₀ h₁ hA hdet D hD hForm) 5
  let e : twoTerm (L₁ h₀ h₁ hA hdet D hD hForm) 5 = (S h₀ h₁ hA hdet D hD hForm).X₂ :=
    (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm).symm
  exact m ≫ eqToHom e

private theorem witnessRegularToCompactLog_normalized :
    witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫
      eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm) =
    twoTermHom (f := R₁ h₀ h₁ hA hdet D hD) (g := L₁ h₀ h₁ hA hdet D hD hForm)
      ((F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 4))
      ((F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 5))
      (regularToLog_comm h₀ h₁ hA hdet D hD hForm) 5 := by
  unfold witnessRegularToCompactLog
  rw [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

theorem witnessRegularToCompactLog_previous :
    (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫
      eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm)).hom.f 4 ≫
      (twoTermPreviousTermIso (L₁ h₀ h₁ hA hdet D hD hForm) 5).hom =
    (twoTermPreviousTermIso (R₁ h₀ h₁ hA hdet D hD) 5).hom ≫
      (F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 4) := by
  rw [witnessRegularToCompactLog_normalized]
  exact twoTermHom_previous _ _ (regularToLog_comm h₀ h₁ hA hdet D hD hForm) 5

theorem witnessRegularToCompactLog_last :
    (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫
      eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm)).hom.f 5 ≫
      (twoTermLastTermIso (L₁ h₀ h₁ hA hdet D hD hForm) 5).hom =
    (twoTermLastTermIso (R₁ h₀ h₁ hA hdet D hD) 5).hom ≫
      (F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm 5) := by
  rw [witnessRegularToCompactLog_normalized]
  exact twoTermHom_last _ _ (regularToLog_comm h₀ h₁ hA hdet D hD hForm) 5

local instance regularToRelaxedStrictClosed : IsClosedImmersion (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private abbrev relaxedBasis := CartierResidueChart.relaxed_isBasis
  (Y := Y h₀ h₁ hA hdet D hD) (i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD)
  (E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD)
  (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
private abbrev exceptionalInvertible := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev relaxedFive := strictLogToRelaxedFive (Y := Y h₀ h₁ hA hdet D hD)
  (i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD)
  (E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD)
  (exceptionalInvertible h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
  (relaxedBasis h₀ h₁ hA hdet D hD hForm)

/-- The degree-five regular exterior term maps to the actual relaxed
double-pole coefficient by the two algebraic inclusions. -/
def witnessRegularToRelaxedFive : exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 5 ⟶
    witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD :=
  a h₀ h₁ hA hdet D hD hForm 5 ≫ relaxedFive h₀ h₁ hA hdet D hD hForm

private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD

private def singleTermMap {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) (n : ℤ) :
    single A n ⟶ single B n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage (X := single A n) (Y := single B n)
    ((CochainComplex.singleFunctor C n).map f)

private theorem singleTermMap_comp {C : Type*} [Category C] [Abelian C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (n : ℤ) : singleTermMap (f ≫ g) n = singleTermMap f n ≫ singleTermMap g n := by
  apply (CochainComplex.Plus.fullyFaithfulι C).map_injective
  simp only [singleTermMap,Functor.FullyFaithful.map_preimage,Functor.map_comp]

set_option maxHeartbeats 6400000 in
theorem witnessRegularToRelaxed_lastTerm :
    lastTermInclusion (R₁ h₀ h₁ hA hdet D hD) 5 ≫
      witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫ t h₀ h₁ hA hdet D hD hForm =
    singleTermMap ((F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)) 5 ≫
      lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 := by
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let a₄ := F₀.map (a h₀ h₁ hA hdet D hD hForm 4)
  let a₅ := F₀.map (a h₀ h₁ hA hdet D hD hForm 5)
  let i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  let : IsClosedImmersion i := regularToRelaxedStrictClosed h₀ h₁ hA hdet D hD
  let E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
  let hE := exceptionalInvertible h₀ h₁ hA hdet D hD
  let hT₀ := hT h₀ h₁ hA hdet D hD hForm
  let hR := relaxedBasis h₀ h₁ hA hdet D hD hForm
  let b₄ := F₀.map (strictLogToRelaxedFour (Y := Y₀) (i := i) (E := E) hE hT₀ hR)
  let b₅ := F₀.map (relaxedFive h₀ h₁ hA hdet D hD hForm)
  let ha := regularToLog_comm h₀ h₁ hA hdet D hD hForm
  let hb := strictLogToRelaxed_comm (Y := Y₀) (i := i) (E := E) hE hT₀ hR
  let m := twoTermHom a₄ a₅ ha 5
  let q := twoTermHom b₄ b₅ hb 5
  let e := witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm
  have hEq : eqToHom e.symm ≫ eqToHom e = 𝟙 _ := by simp
  change lastTermInclusion (R₁ h₀ h₁ hA hdet D hD) 5 ≫ (m ≫ eqToHom e.symm) ≫
    eqToHom e ≫ q = singleTermMap (F₀.map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)) 5 ≫
      lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5
  simp only [Category.assoc,reassoc_of% hEq]
  change lastTermInclusion (R₁ h₀ h₁ hA hdet D hD) 5 ≫ twoTermHom a₄ a₅ ha 5 ≫ twoTermHom b₄ b₅ hb 5 = _
  rw [← Category.assoc,lastTermInclusion_comp_twoTermHom,Category.assoc,lastTermInclusion_comp_twoTermHom]
  change singleTermMap a₅ 5 ≫ singleTermMap b₅ 5 ≫ _ = _
  have hAB : a₅ ≫ b₅ = F₀.map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm) := by
    change F₀.map _ ≫ F₀.map _ = F₀.map (_ ≫ _)
    exact (F₀.map_comp _ _).symm
  rw [← Category.assoc,← singleTermMap_comp,hAB]
  rfl

theorem witnessRegularToRelaxed_lastTerm_five :
    (lastTermInclusion (R₁ h₀ h₁ hA hdet D hD) 5 ≫ witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫
      t h₀ h₁ hA hdet D hD hForm).hom.f 5 =
    (singleObjXSelf (.up ℤ) 5 ((F h₀ h₁ hA hdet D hD).obj (exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 5))).hom ≫
      (F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm) ≫
      (singleObjXSelf (.up ℤ) 5 ((F h₀ h₁ hA hdet D hD).obj (L h₀ h₁ hA hdet D hD))).inv ≫
      (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5).hom.f 5 := by
  rw [witnessRegularToRelaxed_lastTerm]
  let q := (F h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)
  let j := (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5).hom.f 5
  change ((CochainComplex.singleFunctor (S₀ h₀ h₁ hA hdet D hD) 5).map q).f 5 ≫ j = _
  rw [single_map_f_self]
  simp only [Category.assoc]
  rfl

/-- Read the genuine relaxed top coefficient on the common complement. -/
def witnessRelaxedFiveComplementMap : witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD ⟶
    (Scheme.Modules.pushforward (W h₀ h₁ hA hdet D hD).ι).obj
      (exteriorModuleSheaf (Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)) 5) :=
  (Scheme.Modules.restrictAdjunction (W h₀ h₁ hA hdet D hD).ι).homEquiv _ _
    (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm)).hom

set_option maxHeartbeats 6400000 in
theorem witnessRegularToRelaxedFive_comp_complement :
    witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm ≫
      witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm =
    exteriorModuleSheafToPushforward (j h₀ h₁ hA hdet D hD) 5 := by
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let W₀ := W h₀ h₁ hA hdet D hD
  let T₀ := T h₀ h₁ hA hdet D hD
  let hT₀ := hT h₀ h₁ hA hdet D hD hForm
  let hB₀ := hB h₀ h₁ hA hdet D hD hForm
  let g := j h₀ h₁ hA hdet D hD
  let γ := witnessCrossingIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD
  let α := a h₀ h₁ hA hdet D hD hForm 5
  let β := relaxedFive h₀ h₁ hA hdet D hD hForm
  let ρ := witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm
  let adj := Scheme.Modules.restrictAdjunction W₀.ι
  let u := exteriorModuleSheaf (Over.mk (W₀.ι ≫ Y₀.hom)) 5
  let log := cartierLogModule Y₀ T₀.subschemeι 5 hT₀
  let e := witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm)
  let e' := cartierLogComplementIso g T₀.subschemeι 5 hT₀ γ
  have h : (Scheme.Modules.restrictFunctor W₀.ι).map β ≫ e.hom = e'.hom :=
    witnessStrictToRelaxedFive_commonOpen_comp_ordinary h₀ h₁ hA hdet D hD hForm
  have hβρ : β ≫ ρ = cartierLogAlgebraicComplementMap g T₀.subschemeι 5 hT₀ γ := by
    change β ≫ (adj.homEquiv _ u) e.hom = (adj.homEquiv log u) e'.hom
    exact (adj.homEquiv_naturality_left β e.hom).symm.trans (congrArg (adj.homEquiv log u) h)
  have hα : α = regularToCartierLogModule Y₀ T₀.subschemeι 5 hT₀ :=
    cartierRegularNumeratorInclusion_eq_intrinsic (Z := Y₀) (I := T₀) hT₀ hB₀ 5
  change (α ≫ β) ≫ ρ = _
  calc
    _ = α ≫ (β ≫ ρ) := Category.assoc α β ρ
    _ = α ≫ cartierLogAlgebraicComplementMap g T₀.subschemeι 5 hT₀ γ := congrArg (α ≫ ·) hβρ
    _ = regularToCartierLogModule Y₀ T₀.subschemeι 5 hT₀ ≫ _ := congrArg (· ≫ _) hα
    _ = _ := (cartierLogAlgebraicComplementMap_comp_regular g T₀.subschemeι 5 hT₀ γ).trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct g 5)

private theorem crossing_preimage_empty :
    (T h₀ h₁ hA hdet D hD).subschemeι ⁻¹ᵁ W h₀ h₁ hA hdet D hD = ⊥ := by
  ext x
  constructor
  · intro hx
    change (T h₀ h₁ hA hdet D hD).subschemeι x ∈ W h₀ h₁ hA hdet D hD at hx
    exact witnessCrossingIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD x (by
      change (T h₀ h₁ hA hdet D hD).subschemeι x ∈ (W h₀ h₁ hA hdet D hD).ι.opensRange
      simpa only [Scheme.Opens.opensRange_ι] using hx)
  · exact False.elim

private theorem regularToLog_open_isIso (q : ℕ) :
    IsIso ((A h₀ h₁ hA hdet D hD).map
      ((F h₀ h₁ hA hdet D hD).map (a h₀ h₁ hA hdet D hD hForm q))) := by
  let Z := Y h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact sheafPullback_toSheaf_map_isIso _ _
    (cartierRegularNumeratorInclusion_restrict_isIso (Z := Z)
      (hT h₀ h₁ hA hdet D hD hForm) (hB h₀ h₁ hA hdet D hD hForm) q
      (W h₀ h₁ hA hdet D hD) (crossing_preimage_empty h₀ h₁ hA hdet D hD))

theorem witnessRegularToRelaxedFive_onOpen_isIso :
    IsIso ((A h₀ h₁ hA hdet D hD).map ((F h₀ h₁ hA hdet D hD).map
      (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm))) := by
  let W₀ := W h₀ h₁ hA hdet D hD
  let A₀ := A h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let a₅ := a h₀ h₁ hA hdet D hD hForm 5
  let b₅ := relaxedFive h₀ h₁ hA hdet D hD hForm
  let : IsIso (A₀.map (F₀.map a₅)) := regularToLog_open_isIso h₀ h₁ hA hdet D hD hForm 5
  let : IsIso (A₀.map (F₀.map b₅)) := sheafPullback_toSheaf_map_isIso W₀ b₅
    (witnessCompactResidueToRelaxedFive_restrict_isIso h₀ h₁ hA hdet D hD hForm)
  change IsIso (A₀.map (F₀.map (a₅ ≫ b₅)))
  rw [F₀.map_comp,A₀.map_comp]
  infer_instance

local instance witnessRegularToRelaxedOpenRestrictionZero : (A h₀ h₁ hA hdet D hD).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso ((W h₀ h₁ hA hdet D hD).isOpenEmbedding.sheafPullbackIso Ab)

theorem witnessRegularToCompactLogOnOpen_isIso :
    IsIso (((A h₀ h₁ hA hdet D hD).mapHomologicalComplex (.up ℤ)).map
      ((CochainComplex.Plus.ι (S₀ h₀ h₁ hA hdet D hD)).map
        (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm))) := by
  let Q := CochainComplex.Plus.ι (S₀ h₀ h₁ hA hdet D hD)
  let P := A h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let a₄ := a h₀ h₁ hA hdet D hD hForm 4
  let a₅ := a h₀ h₁ hA hdet D hD hForm 5
  let h := regularToLog_comm h₀ h₁ hA hdet D hD hForm
  let m := twoTermHom (f := R₁ h₀ h₁ hA hdet D hD) (g := L₁ h₀ h₁ hA hdet D hD hForm)
    (F₀.map a₄) (F₀.map a₅) h 5
  let e := eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm).symm
  let G := P.mapHomologicalComplex (.up ℤ)
  let : ∀ k, IsIso ((G.map (Q.map (m ≫ e))).f k) := by
    intro k
    have h₄ := regularToLog_open_isIso h₀ h₁ hA hdet D hD hForm 4
    have h₅ := regularToLog_open_isIso h₀ h₁ hA hdet D hD hForm 5
    let : IsIso (P.map ((Q.map m).f k)) := twoTermHom_map_f_isIso P _ _ h 5 k h₄ h₅
    change IsIso (P.map ((Q.map (m ≫ e)).f k))
    simp only [Functor.map_comp,comp_f]
    infer_instance
  change IsIso (G.map (Q.map (m ≫ e)))
  exact Hom.isIso_of_components _

/-- The canonical inclusion of the regular complex into the relaxed
complex, restricted to the actual common complement. -/
def witnessRegularToRelaxedOnOpen :=
  ((A h₀ h₁ hA hdet D hD).mapHomologicalComplex (.up ℤ)).map
    ((CochainComplex.Plus.ι (S₀ h₀ h₁ hA hdet D hD)).map
      (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫ t h₀ h₁ hA hdet D hD hForm))

theorem witnessRegularToRelaxedOnOpen_isIso : IsIso
    (witnessRegularToRelaxedOnOpen h₀ h₁ hA hdet D hD hForm) := by
  let Q := CochainComplex.Plus.ι (S₀ h₀ h₁ hA hdet D hD)
  let P := A h₀ h₁ hA hdet D hD
  let a := witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm
  let r := t h₀ h₁ hA hdet D hD hForm
  let G := P.mapHomologicalComplex (.up ℤ)
  let : IsIso (G.map (Q.map a)) := witnessRegularToCompactLogOnOpen_isIso h₀ h₁ hA hdet D hD hForm
  let : ∀ k, IsIso ((G.map (Q.map r)).f k) := by
    intro k
    exact witnessCompactResidueToRelaxed_commonOpen_f_isIso h₀ h₁ hA hdet D hD hForm k
  let : IsIso (G.map (Q.map r)) := Hom.isIso_of_components _
  change IsIso (G.map (Q.map (a ≫ r)))
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

#print axioms witnessRegularToCompactLogOnOpen_isIso
#print axioms witnessRegularToRelaxedOnOpen_isIso
#print axioms witnessRegularToRelaxed_lastTerm_five
#print axioms witnessRegularToRelaxedFive_comp_complement
#print axioms witnessRegularToRelaxedFive_onOpen_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
