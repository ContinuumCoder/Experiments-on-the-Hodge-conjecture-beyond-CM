import MumfordUpstream.CubicAmbientAnalyticAtlas
import MumfordUpstream.DivisorNormalGenerator
import OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalPurityNaturality

/-! # Compatibility of the local divisor classes in the compact cubic charts -/

namespace MumfordUpstream.CubicDivisorLocalOrientation

open CategoryTheory Opposite TopologicalSpace Topology Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.DivisorOrientationOverlap
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalPurityNaturality.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalLocalPurity.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 450000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev punctured := ({0} : Set ℂ)ᶜ
private abbrev Z := Set.range witnessInclusion
private abbrev P (n : ℕ) := relativeCohomologyPresheaf Q ambientTop Zᶜ n

/-- The domain of the actual selected affine projective chart. -/
def ambientChartOpen (a : AmbientChartIndex) : Opens ambientTop := ⟨(ambientAnalyticChart a).source, (ambientAnalyticChart a).open_source⟩

/-- The genuine defining equation on an affine projective chart of the compact ambient space. -/
def ambientEquationOnOpen (a : AmbientChartIndex) : TopCat.of (ambientChartOpen a) ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun y => ambientDefiningFunction a (ambientAnalyticChart a y.val),
    (ambientDefiningFunction_contDiff a 0).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (ambientAnalyticChart a).continuousOn)⟩

theorem ambientEquationOnOpen_mapsTo (a : AmbientChartIndex) :
    MapsTo (ambientEquationOnOpen a) (relativeOpenSubspace Zᶜ (ambientChartOpen a)) punctured := by
  intro y hy hz
  apply hy
  have he := (ambientDefiningFunction_zero_iff a (ambientAnalyticChart a y.val)).mp hz
  rw [← ambientAnalyticChart_symm_apply, (ambientAnalyticChart a).left_inv y.property] at he
  exact he

theorem chartImage_mem_overlap (a b : AmbientChartIndex) {y : ambientTop}
    (hy : y ∈ ambientChartOpen a ⊓ ambientChartOpen b) :
    ambientAnalyticChart a y ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source := by
  refine ⟨(ambientAnalyticChart a).map_source hy.1, ?_⟩
  change (ambientAnalyticChart a).symm (ambientAnalyticChart a y) ∈ (ambientAnalyticChart b).source
  rw [(ambientAnalyticChart a).left_inv hy.1]
  exact hy.2

def overlapFactor (a b : AmbientChartIndex) :
    TopCat.of (↑(ambientChartOpen a ⊓ ambientChartOpen b) : Type) ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun y => ambientDefiningFactor a b (ambientAnalyticChart a y.val), by
    have hCont : ContinuousOn (fun y : ambientTop => ambientDefiningFactor a b (ambientAnalyticChart a y))
        ((ambientChartOpen a : Set ambientTop) ∩ (ambientChartOpen b : Set ambientTop)) :=
      (ambientDefiningFactor_contDiffOn a b ω).continuousOn.comp
        ((ambientAnalyticChart a).continuousOn.mono inter_subset_left) (fun _ hy => chartImage_mem_overlap a b hy)
    exact continuousOn_iff_continuous_domRestrict.mp hCont⟩

/-- The class obtained by pulling back from the complex normal line in the chosen chart. -/
def localRelativeClass (a : AmbientChartIndex) (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (P n).obj (op (ambientChartOpen a)) :=
  @divisorEquationClass ambientTop Z (ambientChartOpen a) n
    (ambientEquationOnOpen a) (ambientEquationOnOpen_mapsTo a) α

/-- The actual overlap maps, including the ambient base inversion, preserve the germs of
local divisor classes pulled back from the punctured complex line. -/
theorem cubicDivisorEquationClass_germ_eq (a b : AmbientChartIndex) (n : ℕ)
    (x : ambientTop) (ha : x ∈ ambientChartOpen a) (hb : x ∈ ambientChartOpen b)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (P n).germ (ambientChartOpen a) x ha (localRelativeClass a n α) =
      (P n).germ (ambientChartOpen b) x hb (localRelativeClass b n α) := by
  let W := ambientChartOpen a ⊓ ambientChartOpen b
  let g := overlapFactor a b
  have hx : x ∈ W := ⟨ha, hb⟩
  have hm (y : W) : ambientEquationOnOpen b ⟨y.val, y.property.2⟩ =
      g y * ambientEquationOnOpen a ⟨y.val, y.property.1⟩ := by
    change ambientDefiningFunction b (ambientAnalyticChart b y.val) =
      ambientDefiningFactor a b (ambientAnalyticChart a y.val) * ambientDefiningFunction a (ambientAnalyticChart a y.val)
    have h := ambientDefiningFunction_eq_mul_factor a b (ambientAnalyticChart a y.val)
      (chartImage_mem_overlap a b y.property)
    change ambientDefiningFunction b (ambientAnalyticChart b ((ambientAnalyticChart a).symm
      (ambientAnalyticChart a y.val))) = _ at h
    rwa [(ambientAnalyticChart a).left_inv y.property.1] at h
  have hg : g ⟨x, hx⟩ ≠ 0 := ambientDefiningFactor_ne_zero a b (ambientAnalyticChart a x)
    (chartImage_mem_overlap a b hx)
  exact @divisorEquationGerm_eq_of_overlap ambientTop Z (ambientChartOpen a) (ambientChartOpen b) W
    inf_le_left inf_le_right n x hx (ambientEquationOnOpen a) (ambientEquationOnOpen b) g
    (ambientEquationOnOpen_mapsTo a) (ambientEquationOnOpen_mapsTo b) hm hg α

/-- The sheafification of rational relative singular cohomology for the complement of the cubic. -/
def ambientDivisorCohomologySheaf (n : ℕ) : ambientTop.Sheaf (ModuleCat.{0} ℚ) :=
  (presheafToSheaf (Opens.grothendieckTopology ambientTop) (ModuleCat.{0} ℚ)).obj (P n)

/-- Sheafification of the actual local relative cohomology groups. -/
def divisorSheafificationUnit (n : ℕ) : (P n) ⟶ (ambientDivisorCohomologySheaf n).presheaf :=
  toSheafify (Opens.grothendieckTopology ambientTop) (P n)

/-- Sheafification preserves the genuine relative cohomology stalk of the compact cubic. -/
def ambientDivisorCohomologySheafStalkIso (n : ℕ) (x : ambientTop) :
    (ambientDivisorCohomologySheaf n).presheaf.stalk x ≅ (P n).stalk x := by
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map (divisorSheafificationUnit n)
  let hf : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := ambientTop) x (ModuleCat.{0} ℚ) (P n)
  exact (@asIso _ _ _ _ f hf).symm

/-- The chart normal class viewed as a section of the relative cohomology sheaf. -/
def localOrientationClass (n : ℕ) (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n)
    (a : AmbientChartIndex) : (ambientDivisorCohomologySheaf n).presheaf.obj (op (ambientChartOpen a)) :=
  (divisorSheafificationUnit n).app _ (localRelativeClass a n α)

private theorem localOrientationClass_compatible (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    TopCat.Presheaf.IsCompatible (ambientDivisorCohomologySheaf n).presheaf
      ambientChartOpen (localOrientationClass n α) := by
  intro a b
  let F := ambientDivisorCohomologySheaf n
  apply TopCat.Presheaf.section_ext F
  intro x hx
  rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
  let e := divisorSheafificationUnit n
  let j := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map e
  have ha := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen a) x hx.1 e (localRelativeClass a n α)
  have hb := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen b) x hx.2 e (localRelativeClass b n α)
  exact ha.symm.trans ((congrArg (fun v => j v) (cubicDivisorEquationClass_germ_eq a b n x hx.1 hx.2 α)).trans hb)

/-- Pullback of a punctured-line relative class by the chart equations gives a global
section of the actual relative cohomology sheaf of the compact cubic's complement. -/
theorem existsUnique_globalDivisorOrientationClass (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    ∃! s : (ambientDivisorCohomologySheaf n).presheaf.obj (op ⊤),
      ∀ a : AmbientChartIndex,
        (ambientDivisorCohomologySheaf n).presheaf.map (homOfLE (le_top : ambientChartOpen a ≤ ⊤)).op s =
          localOrientationClass n α a := by
  apply (ambientDivisorCohomologySheaf n).existsUnique_gluing' ambientChartOpen ⊤ (fun _ => homOfLE le_top) _
    (localOrientationClass n α) (localOrientationClass_compatible n α)
  intro x _
  rw [Opens.mem_iSup]
  exact ambientAnalyticCharts_cover x

private theorem equation_matches_normalCoordinate (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    ∃ (c : AmbientChartIndex) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (N : ImmersionNormalPair E ℂ witnessInclusion a) (h : N.openNeighborhood ≤ ambientChartOpen c),
      ((Opens.toTopCat ambientTop).map (homOfLE h)) ≫ ambientEquationOnOpen c = N.normalCoordinate := by
  obtain ⟨b, p, i, N, he⟩ := compactRegularEquationNormalPair a ha
  let c : AmbientChartIndex := (b, p)
  have h : N.openNeighborhood ≤ ambientChartOpen c := by
    intro y hy
    obtain ⟨z, hz, _⟩ := he y hy
    change y ∈ (ambientAnalyticChart c).source
    rw [ambientAnalyticChart_source]
    exact ⟨(modelToPatch p).symm z, by simpa only
      [ambientChartParametrization, c, ContinuousLinearEquiv.apply_symm_apply] using hz⟩
  refine ⟨c, _, inferInstance, inferInstance, N, h, ?_⟩
  ext y
  obtain ⟨z, hz, hz'⟩ := he y.val y.property
  have hA : (ambientAnalyticChart c).symm ((modelToPatch p).symm z) = y.val := by
    rw [ambientAnalyticChart_symm_apply]
    simp only [ambientChartParametrization, c, ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  have hT : (modelToPatch p).symm z ∈ (ambientAnalyticChart c).target := by
    rw [ambientAnalyticChart_target]
    exact mem_univ _
  have hCoord : ambientAnalyticChart c y.val = (modelToPatch p).symm z :=
    (congrArg (ambientAnalyticChart c) hA).symm.trans ((ambientAnalyticChart c).right_inv hT)
  change ambientDefiningFunction c (ambientAnalyticChart c y.val) = (N.ambientChart y.val).2
  rw [hCoord]
  simpa only [ambientDefiningFunction, c, ContinuousLinearEquiv.apply_symm_apply] using hz'.symm

private theorem normalClassGerm (a : CompactWitness) (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) (hα : α ≠ 0)
    (c : AmbientChartIndex) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ImmersionNormalPair E ℂ witnessInclusion a) (h : N.openNeighborhood ≤ ambientChartOpen c)
    (he : ((Opens.toTopCat ambientTop).map (homOfLE h)) ≫ ambientEquationOnOpen c = N.normalCoordinate) :
    (P n).germ (ambientChartOpen c) (witnessInclusion a) (h N.point_mem_neighborhood)
      (localRelativeClass c n α) ≠ 0 := by
  have hG : (P n).germ (ambientChartOpen c) (witnessInclusion a) (h N.point_mem_neighborhood)
        (localRelativeClass c n α) = (N.normalStalkCohomologyIso n).hom α := by
    exact divisorClassGerm_eq_normalStalk N h n (ambientEquationOnOpen c) (ambientEquationOnOpen_mapsTo c) he α
  rw [hG]
  intro h0
  exact hα ((N.normalStalkCohomologyIso n).toLinearEquiv.injective (by simpa using h0))

/-- For a nonzero class of the punctured normal line, the global section has
nonzero germ at every regular point of the compact cubic. In degree two
this gives a generator of the local rational support line. -/
theorem globalDivisorOrientationClass_germ_ne_zero (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) (hα : α ≠ 0)
    (s : (ambientDivisorCohomologySheaf n).presheaf.obj (op ⊤))
    (hs : ∀ c : AmbientChartIndex,
      (ambientDivisorCohomologySheaf n).presheaf.map (homOfLE (le_top : ambientChartOpen c ≤ ⊤)).op s =
        localOrientationClass n α c) (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    (ambientDivisorCohomologySheaf n).presheaf.germ ⊤ (witnessInclusion a) (by trivial) s ≠ 0 := by
  obtain ⟨c, E, _, _, N, h, he⟩ := equation_matches_normalCoordinate a ha
  let y := witnessInclusion a
  let hy : y ∈ ambientChartOpen c := h N.point_mem_neighborhood
  have hNormal := normalClassGerm a n α hα c N h he
  let F := ambientDivisorCohomologySheaf n
  let e := divisorSheafificationUnit n
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map e
  let : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := ambientTop) y (ModuleCat.{0} ℚ) (P n)
  rw [← F.presheaf.germ_res_apply (homOfLE (le_top : ambientChartOpen c ≤ ⊤)) y hy, hs c]
  intro h0
  have h0' := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen c) y hy e (localRelativeClass c n α)
  apply hNormal ((asIso f).toLinearEquiv.injective ?_)
  change f ((P n).germ (ambientChartOpen c) y hy (localRelativeClass c n α)) = f 0
  exact (h0'.trans h0).trans f.hom.map_zero.symm

private def normalLineTopCohomologyIso : relativeSingularCohomology Q (TopCat.of ℂ) punctured 2 ≅ Q := by
  simpa only [finiteComplexLocalCohomology, Module.finrank_self] using finiteComplexTopCohomologyIso ℂ

/-- The normalized relative orientation class of the complex line. -/
def normalLineOrientation : relativeSingularCohomology Q (TopCat.of ℂ) punctured 2 :=
  normalLineTopCohomologyIso.inv 1

private theorem transportedIso_inverse {A B C : ModuleCat.{0} ℚ} (h : A = B)
    (e : A ≅ C) (x : C) :
    ((congrArg (fun T => T ≅ C) h).mp e).inv x = eqToHom h (e.inv x) := by
  subst B
  rfl

/-- Under any complex normal coordinate the positive line generator is
the pullback of the standard local rational dual class. -/
theorem normalLineOrientation_eq_standard (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    normalLineOrientation =
      (complexLinearLocalCohomologyIso e 2).hom (complexNormalRationalDualClass 1) := by
  let h := Module.finrank_self ℂ
  let c := finiteComplexCoordinates ℂ
  have hc := complexCoordinateLocalClass_cast h c
  have he := complexCoordinateLocalClass_eq
    (cast (congrArg (fun n => ℂ ≃L[ℂ] (Fin n → ℂ)) h) c) e
  change _ = complexCoordinateLocalClass e
  rw [← (hc.trans he), ← finiteComplexLocalClass_eq_coordinate]
  unfold normalLineOrientation normalLineTopCohomologyIso finiteComplexLocalClass
  exact transportedIso_inverse (congrArg (fun n => finiteComplexLocalCohomology ℂ (2 * n)) h)
    (finiteComplexTopCohomologyIso ℂ) 1

theorem normalLineOrientation_ne_zero : normalLineOrientation ≠ 0 := by
  intro h
  apply (one_ne_zero : (1 : ℚ) ≠ 0)
  apply normalLineTopCohomologyIso.toLinearEquiv.symm.injective
  change normalLineOrientation = normalLineTopCohomologyIso.inv 0
  exact h.trans normalLineTopCohomologyIso.inv.hom.map_zero.symm

/-- The relative cohomology sheaf of the compact cubic in degree two carries the
global normal class obtained from the complex orientation of the normal line. -/
def compactCubicDivisorOrientation : (ambientDivisorCohomologySheaf 2).presheaf.obj (op ⊤) :=
  Classical.choose (existsUnique_globalDivisorOrientationClass 2 normalLineOrientation)

theorem compactCubicDivisorOrientation_restrict (a : AmbientChartIndex) :
    (ambientDivisorCohomologySheaf 2).presheaf.map (homOfLE (le_top : ambientChartOpen a ≤ ⊤)).op
        compactCubicDivisorOrientation = localOrientationClass 2 normalLineOrientation a :=
  (Classical.choose_spec (existsUnique_globalDivisorOrientationClass 2 normalLineOrientation)).1 a

/-- The chosen global normal section has the positive complex Thom class
as its actual germ at every smooth point of the divisor. -/
theorem compactCubicDivisorOrientation_germ_eq_positiveNormal
    (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (N : ImmersionNormalPair E ℂ witnessInclusion a),
      (ambientDivisorCohomologySheafStalkIso 2 (witnessInclusion a)).hom
          ((ambientDivisorCohomologySheaf 2).presheaf.germ ⊤ (witnessInclusion a) (by trivial)
            compactCubicDivisorOrientation) =
        (N.normalStalkCohomologyIso 2).hom normalLineOrientation := by
  obtain ⟨c,E,_,_,N,h,he⟩ := equation_matches_normalCoordinate a ha
  refine ⟨E,‹NormedAddCommGroup E›,‹NormedSpace ℝ E›,N,?_⟩
  let y := witnessInclusion a
  let hy : y ∈ ambientChartOpen c := h N.point_mem_neighborhood
  let F := ambientDivisorCohomologySheaf 2
  let e := divisorSheafificationUnit 2
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map e
  let : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := ambientTop) y (ModuleCat.{0} ℚ) (P 2)
  let α := normalLineOrientation
  change (asIso f).inv (F.presheaf.germ ⊤ y _ compactCubicDivisorOrientation) = _
  rw [← F.presheaf.germ_res_apply (homOfLE (le_top : ambientChartOpen c ≤ ⊤)) y hy,
    compactCubicDivisorOrientation_restrict]
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen c) y hy e
    (localRelativeClass c 2 α)
  change f ((P 2).germ (ambientChartOpen c) y hy (localRelativeClass c 2 α)) =
    F.presheaf.germ (ambientChartOpen c) y hy (localOrientationClass 2 α c) at hg
  let β : (P 2).stalk y := (P 2).germ (ambientChartOpen c) y hy (localRelativeClass c 2 α)
  have hInv : (asIso f).inv (f β) = β := Iso.hom_inv_id_apply (asIso f) β
  exact (congrArg ((asIso f).inv) hg.symm).trans (hInv.trans
    (divisorClassGerm_eq_normalStalk N h 2 (ambientEquationOnOpen c) (ambientEquationOnOpen_mapsTo c) he α))

theorem compactCubicDivisorOrientation_germ_ne_zero (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    (ambientDivisorCohomologySheaf 2).presheaf.germ ⊤ (witnessInclusion a) (by trivial)
      compactCubicDivisorOrientation ≠ 0 :=
  globalDivisorOrientationClass_germ_ne_zero 2 normalLineOrientation normalLineOrientation_ne_zero
    compactCubicDivisorOrientation
    (Classical.choose_spec (existsUnique_globalDivisorOrientationClass 2 normalLineOrientation)).1 a ha

#print axioms cubicDivisorEquationClass_germ_eq
#print axioms normalLineOrientation_eq_standard
#print axioms existsUnique_globalDivisorOrientationClass
#print axioms globalDivisorOrientationClass_germ_ne_zero
#print axioms compactCubicDivisorOrientation_germ_eq_positiveNormal
#print axioms compactCubicDivisorOrientation_germ_ne_zero

end

end MumfordUpstream.CubicDivisorLocalOrientation
