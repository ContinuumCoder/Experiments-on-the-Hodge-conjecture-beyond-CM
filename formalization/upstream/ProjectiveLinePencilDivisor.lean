import MumfordUpstream.ProjectiveLineReciprocalFunction
import MumfordUpstream.ReciprocalPencilDivisor

/-! Pullback of the reciprocal parameter to a dominant pencil on an
integral Noetherian scheme and its two actual Cartier divisors. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.PiExponent.ProjectiveLine
open OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction
open OAI.AlgebraicGeometry.Divisors.LineBundles
open RationalDivisorRestriction.BundleCycles RegularDivisor.BundleCycles
open GenericFieldComposition.BundleCycles
open MumfordUpstream.PolynomialFibrePrincipalOpen (equation evalPoint fibre_range)
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev P := projectiveLine ℂ
private abbrev A := Spec (.of ℂ[X])

private local instance : IsIntegral P :=
  MumfordUpstream.ProjectiveLineValuationStalks.complexProjectiveLine_isIntegral

private theorem pencil_genericPoint {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P) [IsDominant f] :
    f (genericPoint Y) = genericPoint P := by
  have h := (genericPoint_spec Y).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_eq] at h
  exact h.eq (genericPoint_spec P)

abbrev projectiveLinePencilChart {Y : Scheme} (f : Y ⟶ P) (v : Bool) :=
  pullback f (chartMap ℂ v)

abbrev projectiveLinePencilChartInclusion {Y : Scheme} (f : Y ⟶ P) (v : Bool) :
    projectiveLinePencilChart f v ⟶ Y :=
  pullback.fst f (chartMap ℂ v)

abbrev projectiveLinePencilChartProjection {Y : Scheme} (f : Y ⟶ P) (v : Bool) :
    projectiveLinePencilChart f v ⟶ A :=
  pullback.snd f (chartMap ℂ v)

instance projectiveLinePencilChart_integral {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] (v : Bool) : IsIntegral (projectiveLinePencilChart f v) := by
  have hg : genericPoint Y ∈ Set.range (projectiveLinePencilChartInclusion f v) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨genericPoint A, (genericPoint_eq_of_isOpenImmersion (chartMap ℂ v)).trans
      (pencil_genericPoint f).symm⟩
  obtain ⟨x, _⟩ := hg
  let : Nonempty (projectiveLinePencilChart f v) := ⟨x⟩
  exact isIntegral_of_isOpenImmersion (projectiveLinePencilChartInclusion f v)

instance projectiveLinePencilChart_noetherian {Y : Scheme} [IsNoetherian Y] (f : Y ⟶ P)
    (v : Bool) : IsNoetherian (projectiveLinePencilChart f v) :=
  Open.ImmersionNoetherian.BundleCycles.openImmersion_isNoetherian (projectiveLinePencilChartInclusion f v)

/-- The section is the pullback of the ordinary affine coordinate,
including on the chart at infinity. -/
def projectiveLinePencilChartParameter {Y : Scheme} (f : Y ⟶ P) (v : Bool) :
    Γ(projectiveLinePencilChart f v, ⊤) :=
  (projectiveLinePencilChartProjection f v).appTop (equation 0)

private theorem genericFieldMap_globalSection' {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) (r : Γ(Y, ⊤)) :
    genericFieldMap f hf (globalFunctionFieldElement Y r) =
      globalFunctionFieldElement X (f.appTop r) := by
  have h := genericFieldMap_germ_appLE f hf ⊤ ⊤ (by simp)
  have he : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    change f.app ⊤ ≫ X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))) = f.app ⊤
    exact (congrArg (fun t => f.appTop ≫ t)
      (X.presheaf.map_id (Opposite.op (⊤ : X.Opens)))).trans (Category.comp_id _)
  rw [he] at h
  exact ConcreteCategory.congr_hom h r

private theorem pencil_chart_genericPoint {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] (v : Bool) :
    projectiveLinePencilChartProjection f v (genericPoint (projectiveLinePencilChart f v)) =
      genericPoint A := by
  let i := projectiveLinePencilChartInclusion f v
  let q := projectiveLinePencilChartProjection f v
  let j := chartMap ℂ v
  apply j.isOpenEmbedding.isEmbedding.injective
  have h := congrArg (fun m : projectiveLinePencilChart f v ⟶ P =>
    m (genericPoint (projectiveLinePencilChart f v))) (pullback.condition (f := f) (g := j))
  change f (i (genericPoint (projectiveLinePencilChart f v))) =
    j (q (genericPoint (projectiveLinePencilChart f v))) at h
  rw [genericPoint_eq_of_isOpenImmersion i, pencil_genericPoint f] at h
  exact h.symm.trans (genericPoint_eq_of_isOpenImmersion j).symm

private theorem pencil_chart_field_comparison {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] (v : Bool) (g : P.functionField) :
    openFunctionFieldMap (projectiveLinePencilChartInclusion f v)
      (genericFieldMap f (pencil_genericPoint f) g) =
    genericFieldMap (projectiveLinePencilChartProjection f v) (pencil_chart_genericPoint f v)
      (openFunctionFieldMap (chartMap ℂ v) g) := by
  let i := projectiveLinePencilChartInclusion f v
  let q := projectiveLinePencilChartProjection f v
  let j := chartMap ℂ v
  have hi := genericPoint_eq_of_isOpenImmersion i
  have hj := genericPoint_eq_of_isOpenImmersion j
  have hq := pencil_chart_genericPoint f v
  have hf := pencil_genericPoint f
  have h := genericFieldMap_congr (pullback.condition (f := f) (g := j))
    ((congrArg f hi).trans hf) ((congrArg j hq).trans hj)
  rw [genericFieldMap_comp i f hi hf, genericFieldMap_comp q j hq hj] at h
  exact ConcreteCategory.congr_hom h g

private theorem pencil_chart_cover {Y : Scheme} (f : Y ⟶ P) :
    Set.range (projectiveLinePencilChartInclusion f false) ∪
      Set.range (projectiveLinePencilChartInclusion f true) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  have hy : f y ∈ ⨆ v : Bool, (chartMap ℂ v).opensRange := by rw [chartMap_cover]; trivial
  obtain ⟨v, hv⟩ := Opens.mem_iSup.mp hy
  have h : y ∈ Set.range (projectiveLinePencilChartInclusion f v) := by
    rw [Scheme.Pullback.range_fst]
    exact hv
  cases v
  · exact Or.inl h
  · exact Or.inr h

def projectiveLinePencilRationalFunction {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] (r : P.functionField) : Y.functionField :=
  genericFieldMap f (pencil_genericPoint f) r

theorem projectiveLinePencilRationalFunction_ne_zero {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] {r : P.functionField} (hr : r ≠ 0) :
    projectiveLinePencilRationalFunction f r ≠ 0 :=
  (map_ne_zero_iff _ (genericFieldMap f (pencil_genericPoint f)).hom.injective).mpr hr

theorem projectiveLinePencilRationalFunction_openRestriction {Y V : Scheme}
    [IsIntegral Y] [IsIntegral V] (f : Y ⟶ P) (i : V ⟶ Y)
    [IsDominant f] [IsOpenImmersion i] [IsDominant (i ≫ f)] (r : P.functionField) :
    openFunctionFieldMap i (projectiveLinePencilRationalFunction f r) =
      projectiveLinePencilRationalFunction (i ≫ f) r := by
  have hi := genericPoint_eq_of_isOpenImmersion i
  have hf := pencil_genericPoint f
  exact ConcreteCategory.congr_hom (genericFieldMap_comp i f hi hf).symm r

/-- A fixed rational coordinate is computed by the two chart functions. -/
theorem projectiveLinePencil_regularCompatibility {Y : Scheme} [IsIntegral Y] (f : Y ⟶ P)
    [IsDominant f] (r : P.functionField) (hr : r ≠ 0)
    (h₀ : openFunctionFieldMap (chartMap ℂ false) r = globalFunctionFieldElement A (equation 0))
    (h₁ : openFunctionFieldMap (chartMap ℂ true) r⁻¹ = globalFunctionFieldElement A (equation 0))
    (v : Bool) :
    projectiveLinePencilChartParameter f v ≠ 0 ∧
    openFunctionFieldMap (projectiveLinePencilChartInclusion f v)
      (if v then (projectiveLinePencilRationalFunction f r)⁻¹ else projectiveLinePencilRationalFunction f r) =
        globalFunctionFieldElement (projectiveLinePencilChart f v) (projectiveLinePencilChartParameter f v) := by
  let m := (genericFieldMap f (pencil_genericPoint f)).hom
  let g := projectiveLinePencilRationalFunction f r
  have hg : g ≠ 0 := projectiveLinePencilRationalFunction_ne_zero f hr
  have hChart : openFunctionFieldMap (projectiveLinePencilChartInclusion f v) (if v then g⁻¹ else g) =
      globalFunctionFieldElement (projectiveLinePencilChart f v) (projectiveLinePencilChartParameter f v) := by
    have hIf : (if v then g⁻¹ else g) = m (if v then r⁻¹ else r) := by
      cases v <;> simp [g, m, projectiveLinePencilRationalFunction, map_inv₀]
    have hRead : openFunctionFieldMap (chartMap ℂ v) (if v then r⁻¹ else r) =
        globalFunctionFieldElement A (equation 0) := by
      cases v
      · exact h₀
      · exact h₁
    rw [hIf]
    change openFunctionFieldMap (projectiveLinePencilChartInclusion f v)
        (genericFieldMap f (pencil_genericPoint f) (if v then r⁻¹ else r)) = _
    rw [pencil_chart_field_comparison, hRead, genericFieldMap_globalSection']
    rfl
  refine ⟨fun h => ?_, hChart⟩
  have hNonzero : (if v then g⁻¹ else g) ≠ 0 := by
    cases v
    · exact hg
    · exact inv_ne_zero hg
  apply (map_ne_zero_iff _ (openFunctionFieldMap (projectiveLinePencilChartInclusion f v)).hom.injective).mpr hNonzero
  rw [hChart, h]
  exact map_zero _

/-- The principal divisor of the pulled-back rational parameter is
computed by the two actual regular equations with their lengths. -/
theorem exists_projectiveLinePencil_divisor {Y : Scheme} [IsIntegral Y] [IsNoetherian Y]
    (f : Y ⟶ P) [IsDominant f] :
    ∃ g : Y.functionField, g ≠ 0 ∧ ∀ v : Bool, projectiveLinePencilChartParameter f v ≠ 0 ∧
      openFunctionFieldMap (projectiveLinePencilChartInclusion f v) (if v then g⁻¹ else g) =
        globalFunctionFieldElement (projectiveLinePencilChart f v) (projectiveLinePencilChartParameter f v) := by
  obtain ⟨r, hr, h₀, h₁⟩ := exists_projectiveLine_reciprocalFunction
  exact ⟨projectiveLinePencilRationalFunction f r, projectiveLinePencilRationalFunction_ne_zero f hr,
    projectiveLinePencil_regularCompatibility f r hr h₀ h₁⟩

theorem exists_projectiveLinePencil_divisor_eq {Y : Scheme} [IsIntegral Y] [IsNoetherian Y]
    (f : Y ⟶ P) [IsDominant f] :
    ∃ g : Y.functionField, g ≠ 0 ∧
      rationalPrincipalPointDivisor Y g =
        Finsupp.mapDomain (projectiveLinePencilChartInclusion f false)
          (rationalPrincipalPointDivisor (projectiveLinePencilChart f false)
            (globalFunctionFieldElement _ (projectiveLinePencilChartParameter f false))) -
        Finsupp.mapDomain (projectiveLinePencilChartInclusion f true)
          (rationalPrincipalPointDivisor (projectiveLinePencilChart f true)
            (globalFunctionFieldElement _ (projectiveLinePencilChartParameter f true))) := by
  obtain ⟨g, hg, h⟩ := exists_projectiveLinePencil_divisor f
  have hCover (x : Y) : x ∈ Set.range (projectiveLinePencilChartInclusion f false) ∨
      x ∈ Set.range (projectiveLinePencilChartInclusion f true) := by
    rw [← Set.mem_union, pencil_chart_cover f]
    trivial
  exact ⟨g, hg, principalPointDivisor_eq_reciprocalRegularDivisors
    (projectiveLinePencilChartInclusion f false) (projectiveLinePencilChartInclusion f true)
    hCover _ (h false).1 _ (h true).1 g (h false).2 (h true).2⟩

/-- A nonzero coefficient in either affine chart lies on its actual
zero fibre. -/
theorem pencilChart_divisor_support_zero {Y : Scheme} [IsIntegral Y] [IsNoetherian Y]
    (f : Y ⟶ P) [IsDominant f] (v : Bool) (y : projectiveLinePencilChart f v)
    (h : rationalPrincipalPointDivisor (projectiveLinePencilChart f v)
        (globalFunctionFieldElement _ (projectiveLinePencilChartParameter f v)) y ≠ 0) :
    f (projectiveLinePencilChartInclusion f v y) =
      chartMap ℂ v (evalPoint (0 : ℂ) (IsLocalRing.closedPoint ℂ)) := by
  let q := projectiveLinePencilChartProjection f v
  have hInt : regularFunctionDivisor (projectiveLinePencilChart f v)
      (projectiveLinePencilChartParameter f v) y ≠ 0 := by
    intro hz
    apply h
    rw [rationalPrincipalPointDivisor_apply]
    exact_mod_cast hz
  have hZero := regularFunctionDivisor_support_subset (projectiveLinePencilChart f v)
    (projectiveLinePencilChartParameter f v) (Finsupp.mem_support_iff.mpr hInt)
  change y ∈ ((projectiveLinePencilChart f v).basicOpen (q.appTop (equation 0)) : Set _)ᶜ at hZero
  rw [← fibre_range (IsPullback.of_hasPullback q (evalPoint (0 : ℂ)))] at hZero
  obtain ⟨z, hz⟩ := hZero
  let t := pullback.snd q (evalPoint (0 : ℂ)) z
  have ht : q y = evalPoint (0 : ℂ) t := by
    have hh := congrArg (fun m : pullback q (evalPoint (0 : ℂ)) ⟶ A => m z)
      (pullback.condition (f := q) (g := evalPoint (0 : ℂ)))
    change q (pullback.fst q (evalPoint (0 : ℂ)) z) = _ at hh
    rwa [hz] at hh
  have hConst : t = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  have hq := congrArg (fun m : projectiveLinePencilChart f v ⟶ P => m y)
    (pullback.condition (f := f) (g := chartMap ℂ v))
  change f (projectiveLinePencilChartInclusion f v y) = chartMap ℂ v (q y) at hq
  rw [hq, ht, hConst]

/-- The only components of the pulled-back principal divisor are
components of the two endpoint fibres. -/
theorem projectiveLinePencilRationalFunction_support_endpoints {Y : Scheme}
    [IsIntegral Y] [IsNoetherian Y] (f : Y ⟶ P) [IsDominant f]
    (r : P.functionField) (hr : r ≠ 0)
    (h₀ : openFunctionFieldMap (chartMap ℂ false) r = globalFunctionFieldElement A (equation 0))
    (h₁ : openFunctionFieldMap (chartMap ℂ true) r⁻¹ = globalFunctionFieldElement A (equation 0))
    (z : Y) (hz : rationalPrincipalPointDivisor Y (projectiveLinePencilRationalFunction f r) z ≠ 0) :
    ∃ v : Bool, f z = chartMap ℂ v (evalPoint (0 : ℂ) (IsLocalRing.closedPoint ℂ)) := by
  let i (v : Bool) := projectiveLinePencilChartInclusion f v
  let a (v : Bool) := projectiveLinePencilChartParameter f v
  let c (v : Bool) := rationalPrincipalPointDivisor (projectiveLinePencilChart f v)
    (globalFunctionFieldElement _ (a v))
  have hCover (x : Y) : x ∈ Set.range (i false) ∨ x ∈ Set.range (i true) := by
    rw [← Set.mem_union, pencil_chart_cover f]
    trivial
  have h (v : Bool) := projectiveLinePencil_regularCompatibility f r hr h₀ h₁ v
  have hG : rationalPrincipalPointDivisor Y (projectiveLinePencilRationalFunction f r) =
      Finsupp.mapDomain (i false) (c false) - Finsupp.mapDomain (i true) (c true) :=
    principalPointDivisor_eq_reciprocalRegularDivisors (i false) (i true) hCover
      (a false) (h false).1 (a true) (h true).1 _ (h false).2 (h true).2
  rw [hG, Finsupp.sub_apply] at hz
  have hExists : ∃ v : Bool, Finsupp.mapDomain (i v) (c v) z ≠ 0 := by
    by_cases h₀' : Finsupp.mapDomain (i false) (c false) z = 0
    · refine ⟨true, ?_⟩
      intro h₁'
      exact hz (by rw [h₀', h₁', sub_self])
    · exact ⟨false, h₀'⟩
  obtain ⟨v, hv⟩ := hExists
  have hm : z ∈ Set.range (i v) := by
    by_contra hn
    exact hv (Finsupp.mapDomain_of_notMem_range _ _ hn)
  obtain ⟨y, rfl⟩ := hm
  rw [Finsupp.mapDomain_apply_of_injective (i v).isOpenEmbedding.isEmbedding.injective] at hv
  exact ⟨v, pencilChart_divisor_support_zero f v y hv⟩

#print axioms exists_projectiveLinePencil_divisor_eq
#print axioms pencilChart_divisor_support_zero
#print axioms projectiveLinePencilRationalFunction_support_endpoints

end
end Mumford.Betti
