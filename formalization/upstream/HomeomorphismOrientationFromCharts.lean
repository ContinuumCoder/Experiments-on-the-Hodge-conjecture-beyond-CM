import MumfordUpstream.ContinuousFamilyLocalOrientation
import MumfordUpstream.TopTraceFromLocalOrientation

/-! Normalize the orientation of a homeomorphism by the action of its
centered coordinate transition on integral local homology. -/

namespace MumfordUpstream.HomeomorphismOrientationFromCharts

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric
open LocalChartMaps.Cycles ComplexChartOrientation.Cycles
open LocalHomology.Cycles CenteredChartTransition.Cycles
open ComplexFundamentalNaturality.Cycles
open MumfordUpstream.ContinuousFamilyLocalOrientation
open MumfordUpstream.TopTraceFromLocalOrientation
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev E (d : ℕ) := Fin d → ℂ

variable {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (e : M ≃ₜ N) (a : OpenPartialHomeomorph M (E d)) (b : OpenPartialHomeomorph N (E d))
  (x : M) (hx : x ∈ a.source) (hy : e x ∈ b.source)

private abbrev a₀ := centeredLocalChart a x
private abbrev b₀ := centeredLocalChart b (e x)
private abbrev g := e.toOpenPartialHomeomorph

/-- The actual coordinate change, normalized at the two corresponding points. -/
abbrev centeredTransition : OpenPartialHomeomorph (E d) (E d) :=
  (a₀ a x).symm.trans ((g e).trans (b₀ e b x))

include hx hy in
theorem centeredTransition_zero_mem : 0 ∈ (centeredTransition e a b x).source := by
  have ha0 : a₀ a x x = 0 := centeredLocalChart_at_point a x
  have hAt : 0 ∈ (a₀ a x).target := ha0 ▸ (a₀ a x).map_source hx
  have hai : (a₀ a x).symm 0 = x := ha0 ▸ (a₀ a x).left_inv hx
  change 0 ∈ (a₀ a x).target ∧ (a₀ a x).symm 0 ∈ Set.univ ∧
    e ((a₀ a x).symm 0) ∈ b.source
  rw [hai]
  exact ⟨hAt,Set.mem_univ x,hy⟩

include hx in
theorem centeredTransition_zero : centeredTransition e a b x 0 = 0 := by
  have ha0 : a₀ a x x = 0 := centeredLocalChart_at_point a x
  have hai : (a₀ a x).symm 0 = x := ha0 ▸ (a₀ a x).left_inv hx
  change b₀ e b x (e ((a₀ a x).symm 0)) = 0
  rw [hai]
  exact centeredLocalChart_at_point b (e x)

variable [T2Space M] [T2Space N] [ChartedSpace (E d) M] [ChartedSpace (E d) N]

private theorem localChartComparison :
    (complexChartLocalIso a x hx (2*d)).inv ≫
      (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom ≫
      (complexChartLocalIso b (e x) hy (2*d)).hom =
    (openPartialLocalHomologyIsoTo (X := TopCat.of (E d)) (Y := TopCat.of (E d))
      (centeredTransition e a b x) 0 0 (centeredTransition_zero_mem e a b x hx hy)
      (centeredTransition_zero e a b x hx) (2*d)).hom := by
  let A := a₀ a x
  let B := b₀ e b x
  let G := g e
  have ha0 : A x = 0 := centeredLocalChart_at_point a x
  have hb0 : B (e x) = 0 := centeredLocalChart_at_point b (e x)
  have has : (0 : E d) ∈ A.target := ha0 ▸ A.map_source hx
  have hai : A.symm 0 = x := ha0 ▸ A.left_inv hx
  change (openPartialLocalHomologyIsoTo (X := TopCat.of M) (Y := TopCat.of (E d))
      A x 0 hx ha0 (2*d)).inv ≫
      (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom ≫
      (openPartialLocalHomologyIsoTo (X := TopCat.of N) (Y := TopCat.of (E d))
        B (e x) 0 hy hb0 (2*d)).hom = _
  erw [← openPartialLocalHomologyIsoTo_symm_hom (X := TopCat.of M) (Y := TopCat.of (E d))
    A x 0 hx ha0 (2*d)]
  erw [← homeomorph_pointedLocalHomology_hom (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)]
  erw [openPartialLocalHomologyIsoTo_comp (X := TopCat.of M) (Y := TopCat.of N)
    (Z := TopCat.of (E d)) G B x (e x) 0 (Set.mem_univ x) hy rfl hb0 (2*d)]
  erw [openPartialLocalHomologyIsoTo_comp (X := TopCat.of (E d)) (Y := TopCat.of M)
    (Z := TopCat.of (E d)) A.symm (G.trans B) 0 x 0 has ⟨Set.mem_univ x,hy⟩ hai hb0 (2*d)]

variable [IsManifold 𝓘(ℂ, E d) 1 M] [IsManifold 𝓘(ℂ, E d) 1 N]

theorem complexChartLocalIso_canonical_of_maximalAtlas
    (u : OpenPartialHomeomorph M (E d)) (hu : u ∈ IsManifold.maximalAtlas 𝓘(ℂ,E d) 1 M)
    (y : M) (hy : y ∈ u.source) :
    (complexChartLocalIso u y hy (2*d)).hom (complexCanonicalLocalClass (p := d) y) =
      (ComplexLocalTopHomology.Cycles.complexNormalTopLocalHomologyEquiv d).symm 1 := by
  let J := 𝓘(ℂ,E d)
  let v := chartAt (E d) y
  let idD := Diffeomorph.refl J M 1
  let idH := idD.toHomeomorph
  have hv := mem_chart_source (E d) y
  have ha : (centeredLocalChart v y).MDifferentiable J J :=
    centeredComplexChart_mdifferentiable v (chart_mem_atlas _ _) y
  have hb : u.MDifferentiable J J := by
    obtain ⟨h,h'⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn u).mp hu
    exact ⟨h.mdifferentiableOn one_ne_zero,h'.mdifferentiableOn one_ne_zero⟩
  have hb' : (centeredLocalChart u (idH y)).MDifferentiable J J := by
    unfold centeredLocalChart
    rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
    exact hb.trans (complexTranslation_mdifferentiable (-(u (idH y))))
  have hChart : (centeredTransition idH v u y).MDifferentiable J J :=
    ha.symm.trans ((idD.toOpenPartialHomeomorph_mdifferentiable one_ne_zero).trans hb')
  have hComparison := localChartComparison idH v u y hv hy
  rw [complexMDifferentiableLocalHomologyIsoTo_eq_id _ hChart] at hComparison
  have hid : (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of M) idH y (2*d)).hom = 𝟙 _ := by
    change relativeSingularHomologyMap (𝟙 (TopCat.of M))
      (A := ({y}ᶜ : Set M)) (B := ({y}ᶜ : Set M)) (fun _ hy => hy) (2*d) = 𝟙 _
    exact relativeSingularHomologyMap_id (TopCat.of M) ({y}ᶜ : Set M) (2*d)
  rw [hid,Category.id_comp] at hComparison
  have hEq : (complexChartLocalIso u y hy (2*d)).hom = (complexChartLocalIso v y hv (2*d)).hom := by
    apply (cancel_epi (complexChartLocalIso v y hv (2*d)).inv).mp
    rw [Iso.inv_hom_id]
    exact hComparison
  rw [hEq,complexChartLocalIso_canonical v (chart_mem_atlas _ _) y hv]

include hx hy in
/-- A coordinate transition joined to the inclusion by a centered family
of injections preserves the canonical positive complex orientation. -/
theorem localClass_of_centered_family_of_maximalAtlas
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ,E d) 1 M)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℂ,E d) 1 N)
    (U : TopologicalSpace.Opens (E d)) (hU : (U : Set (E d)) ⊆ (centeredTransition e a b x).source)
    (h0 : 0 ∈ U) (F : unitInterval × U → E d) (hF : Continuous F)
    (hI : ∀ t, Function.Injective (fun z => F (t,z)))
    (hStart : ∀ z : U, F (0,z) - F (0,⟨0,h0⟩) = z.val)
    (hEnd : ∀ z : U, F (1,z) - F (1,⟨0,h0⟩) = centeredTransition e a b x z.val) :
    (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom
      (complexCanonicalLocalClass (p := d) x) = complexCanonicalLocalClass (p := d) (e x) := by
  have hT := localHomologyIsoTo_eq_id_of_centered_family d (centeredTransition e a b x)
    U hU h0 (centeredTransition_zero e a b x hx) F hF hI hStart hEnd (2*d)
  have hC := localChartComparison e a b x hx hy
  rw [hT] at hC
  have hL : (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom ≫
      (complexChartLocalIso b (e x) hy (2*d)).hom =
      (complexChartLocalIso a x hx (2*d)).hom := by
    apply (cancel_epi (complexChartLocalIso a x hx (2*d)).inv).mp
    rw [hC,Iso.inv_hom_id]
  apply (ConcreteCategory.bijective_of_isIso (complexChartLocalIso b (e x) hy (2*d)).hom).injective
  change ((localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom ≫
      (complexChartLocalIso b (e x) hy (2*d)).hom) (complexCanonicalLocalClass (p := d) x) = _
  rw [hL,complexChartLocalIso_canonical_of_maximalAtlas a ha x hx,
    complexChartLocalIso_canonical_of_maximalAtlas b hb (e x) hy]

include hx hy in
theorem localClass_of_centered_family
    (ha : a ∈ atlas (E d) M) (hb : b ∈ atlas (E d) N)
    (U : TopologicalSpace.Opens (E d)) (hU : (U : Set (E d)) ⊆ (centeredTransition e a b x).source)
    (h0 : 0 ∈ U) (F : unitInterval × U → E d) (hF : Continuous F)
    (hI : ∀ t, Function.Injective (fun z => F (t,z)))
    (hStart : ∀ z : U, F (0,z) - F (0,⟨0,h0⟩) = z.val)
    (hEnd : ∀ z : U, F (1,z) - F (1,⟨0,h0⟩) = centeredTransition e a b x z.val) :
    (localSingularHomologyIso (X := TopCat.of M) (Y := TopCat.of N) e x (2*d)).hom
      (complexCanonicalLocalClass (p := d) x) = complexCanonicalLocalClass (p := d) (e x) :=
  localClass_of_centered_family_of_maximalAtlas e a b x hx hy
    (IsManifold.subset_maximalAtlas ha) (IsManifold.subset_maximalAtlas hb)
    U hU h0 F hF hI hStart hEnd

#print axioms complexChartLocalIso_canonical_of_maximalAtlas
#print axioms localClass_of_centered_family

end
end MumfordUpstream.HomeomorphismOrientationFromCharts
