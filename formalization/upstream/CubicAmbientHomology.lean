import MumfordUpstream.CubicProjectiveFibre
import OAI.AlgebraicGeometry.CycleClass.Geometric.Point
import OAI.AlgebraicGeometry.CycleClass.Geometric.RationalSingularChains
import OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient

/-! # Homology of the two ambient charts and their overlap -/

namespace MumfordUpstream.CubicAmbientTopology

open OAI.Kaplansky MumfordUpstream.CubicProjectiveTopology
open CategoryTheory Limits Set Topology ContinuousMap
open scoped ContinuousMap

noncomputable section

/-- Projection away from a contractible factor is a homotopy equivalence. -/
private def contractibleProductProjection (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] : A × B ≃ₕ B :=
  let a := Classical.choose (id_nullhomotopic A)
  { toFun := ContinuousMap.snd
    invFun := (ContinuousMap.const B a).prodMk (ContinuousMap.id B)
    left_inv := by
      change ((ContinuousMap.const A a).prodMap (ContinuousMap.id B)).Homotopic
        ((ContinuousMap.id A).prodMap (ContinuousMap.id B))
      exact (Classical.choose_spec (id_nullhomotopic A)).symm.prodMap (.refl _)
    right_inv := .refl _ }

theorem projectiveFibreHomology_isZero (n : ℕ) (hn : Odd n) :
    IsZero ((integralSingularHomology n).obj (TopCat.of ProjectiveFibre)) :=
  (projectiveSpaceHomology_isZero 4 n (by obtain ⟨k, hk⟩ := hn; omega) (Or.inl hn)).of_iso
    (integralHomologyHomotopyIso projectiveFibreHomeomorph.toHomotopyEquiv n)

/-- The two actual affine-base opens have vanishing odd singular homology. -/
theorem ambientChartHomology_isZero (n : ℕ) (hn : Odd n) :
    IsZero ((integralSingularHomology n).obj (TopCat.of finiteAmbientOpen)) ∧
    IsZero ((integralSingularHomology n).obj (TopCat.of infinityAmbientOpen)) := by
  have hChart := (projectiveFibreHomology_isZero n hn).of_iso
    (integralHomologyHomotopyIso (contractibleProductProjection ℂ ProjectiveFibre) n)
  exact ⟨hChart.of_iso (integralHomologyHomotopyIso finiteAmbientChart.symm.toHomotopyEquiv n),
    hChart.of_iso (integralHomologyHomotopyIso infinityAmbientChart.symm.toHomotopyEquiv n)⟩

private theorem slitPlane_starConvex : StarConvex ℝ (1 : ℂ) Complex.slitPlane := by
  intro z hz a b ha hb hab
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  by_cases hb₀ : b = 0
  · left
    simp only [hb₀, zero_smul, add_zero] at hab ⊢
    simp [hab]
  · rcases hz with hre | him
    · left
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_one]
      exact add_pos_of_nonneg_of_pos ha (mul_pos (lt_of_le_of_ne hb (Ne.symm hb₀)) hre)
    · right
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero hb₀ him

private def leftSlit : Set NonzeroBase := Subtype.val ⁻¹' Complex.slitPlane
private def rightSlit : Set NonzeroBase := (fun z : NonzeroBase => -(z.val : ℂ)) ⁻¹' Complex.slitPlane

private def upperHalf : Set NonzeroBase := {z | 0 < z.val.im}
private def lowerHalf : Set NonzeroBase := {z | z.val.im < 0}

private def leftSlitHomeomorph : leftSlit ≃ₜ Complex.slitPlane :=
  subspaceSubsetHomeomorph Complex.slitPlane ({0}ᶜ : Set ℂ) (fun _ hz => Complex.slitPlane_ne_zero hz)

private def rightSlitHomeomorph : rightSlit ≃ₜ Complex.slitPlane where
  toFun z := ⟨-z.val.val, z.property⟩
  invFun z := ⟨⟨-z.val, neg_ne_zero.mpr (Complex.slitPlane_ne_zero z.property)⟩, by
    change -(-z.val) ∈ Complex.slitPlane
    simpa only [neg_neg] using z.property⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).neg).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.neg).subtype_mk _).subtype_mk (fun z => by
    change -(-z.val) ∈ Complex.slitPlane
    simpa only [neg_neg] using z.property)

private theorem slitBasesCover : leftSlit ∪ rightSlit = univ := by
  apply eq_univ_of_forall
  intro z
  exact Complex.mem_slitPlane_or_neg_mem_slitPlane z.property

private theorem slitBasesIntersection : leftSlit ∩ rightSlit = upperHalf ∪ lowerHalf := by
  ext z
  change (z.val ∈ Complex.slitPlane ∧ -z.val ∈ Complex.slitPlane) ↔ 0 < z.val.im ∨ z.val.im < 0
  simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
  constructor
  · intro h
    by_cases hz : z.val.im = 0
    · have hre := h.1.resolve_right (not_not_intro hz)
      have hre' := h.2.resolve_right (not_not_intro hz)
      linarith
    · exact lt_or_gt_of_ne (Ne.symm hz)
  · rintro (hz | hz)
    · exact ⟨Or.inr (ne_of_gt hz), Or.inr (ne_of_gt hz)⟩
    · exact ⟨Or.inr (ne_of_lt hz), Or.inr (ne_of_lt hz)⟩

private theorem upperHalf_contractible : ContractibleSpace upperHalf := by
  let U : Set ℂ := {z | 0 < z.im}
  let e : upperHalf ≃ₜ U := subspaceSubsetHomeomorph U ({0}ᶜ : Set ℂ) (fun z hz => by
    intro he
    exact (ne_of_gt hz) (congrArg Complex.im he))
  haveI : ContractibleSpace U := (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0).contractibleSpace
    ⟨Complex.I, by norm_num [U]⟩
  exact e.contractibleSpace

private theorem lowerHalf_contractible : ContractibleSpace lowerHalf := by
  let U : Set ℂ := {z | z.im < 0}
  let e : lowerHalf ≃ₜ U := subspaceSubsetHomeomorph U ({0}ᶜ : Set ℂ) (fun z hz => by
    intro he
    exact (ne_of_lt hz) (congrArg Complex.im he))
  haveI : ContractibleSpace U := (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0).contractibleSpace
    ⟨-Complex.I, by norm_num [U]⟩
  exact e.contractibleSpace

private def baseProductOpen {A B : Type} (U : Set A) : Set (A × B) := Prod.fst ⁻¹' U

private def baseProductHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (U : Set A) :
    (baseProductOpen (B := B) U) ≃ₜ U × B where
  toFun p := (⟨p.val.1, p.property⟩, p.val.2)
  invFun p := ⟨(p.1.val, p.2), p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private theorem baseProductHomology_isZero {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (U : Set A) [ContractibleSpace U] (n : ℕ)
    (hB : IsZero ((integralSingularHomology n).obj (TopCat.of B))) :
    IsZero ((integralSingularHomology n).obj (TopCat.of (baseProductOpen (B := B) U))) :=
  hB.of_iso (integralHomologyHomotopyIso ((baseProductHomeomorph U).toHomotopyEquiv.trans
    (contractibleProductProjection U B)) n)

private theorem slitOverlapHomology_isZero : IsZero ((integralSingularHomology 3).obj
    (TopCat.of (baseProductOpen (B := ProjectiveFibre) (leftSlit ∩ rightSlit)))) := by
  rw [slitBasesIntersection, baseProductOpen, preimage_union]
  haveI := upperHalf_contractible
  haveI := lowerHalf_contractible
  let U : Set OverlapAmbient := baseProductOpen upperHalf
  let V : Set OverlapAmbient := baseProductOpen lowerHalf
  let im : OverlapAmbient → ℝ := fun p => p.1.val.im
  have hIm : Continuous im := Complex.continuous_im.comp
    (continuous_subtype_val.comp continuous_fst)
  have hu : IsOpen U := by
    change IsOpen {p : OverlapAmbient | 0 < im p}
    exact isOpen_lt (continuous_const : Continuous fun _ : OverlapAmbient => (0 : ℝ)) hIm
  have hv : IsOpen V := by
    change IsOpen {p : OverlapAmbient | im p < 0}
    exact isOpen_lt hIm (continuous_const : Continuous fun _ : OverlapAmbient => (0 : ℝ))
  have hf := projectiveFibreHomology_isZero 3 (by decide)
  haveI : IsEmpty (U ∩ V : Set OverlapAmbient) := ⟨fun x => by
    have hp : 0 < x.val.1.val.im := x.property.1
    have hn : x.val.1.val.im < 0 := x.property.2
    exact lt_asymm hp hn⟩
  have hEmpty := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.down ℕ) 2).map_isZero
    (OAI.AlgebraicGeometry.CycleClass.Geometric.Point.Cycles.integralSingularChains_isZero_of_isEmpty
      (TopCat.of (U ∩ V : Set OverlapAmbient)))
  exact openUnionHomology_isZero U V hu hv 2 (baseProductHomology_isZero upperHalf 3 hf)
    (baseProductHomology_isZero lowerHalf 3 hf) hEmpty

private def baseProductProjection {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (U : Set A) :
    TopCat.of (baseProductOpen (B := B) U) ⟶ TopCat.of B :=
  TopCat.ofHom (ContinuousMap.snd.comp ⟨Subtype.val, continuous_subtype_val⟩)

private theorem baseProductProjection_homology_isIso {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (U : Set A) [ContractibleSpace (↥U)] (n : ℕ) :
    IsIso ((integralSingularHomology n).map (baseProductProjection (B := B) U)) :=
  (integralHomologyHomotopyIso ((baseProductHomeomorph U).toHomotopyEquiv.trans
    (contractibleProductProjection U B)) n).isIso_hom

private theorem relative_isZero_of_epi_of_isZero {A X : TopCat.{0}} (i : A ⟶ X) [Mono i] (n : ℕ)
    (he : Epi ((integralSingularHomology (n + 1)).map i))
    (hA : IsZero ((integralSingularHomology n).obj A)) : IsZero (relativeSingularHomology i (n + 1)) := by
  haveI := he
  have h : absoluteToRelative i (n + 1) = 0 := (cancel_epi ((integralSingularHomology (n + 1)).map i)).mp
    ((inclusion_absoluteToRelative i (n + 1)).trans (by simp))
  exact (relativeHomology_exact_at_relative i n).isZero_of_both_zeros h (hA.eq_zero_of_tgt _)

private theorem relative_isZero_of_isZero_of_mono {A X : TopCat.{0}} (i : A ⟶ X) [Mono i] (n : ℕ)
    (hX : IsZero ((integralSingularHomology (n + 1)).obj X))
    (hm : Mono ((integralSingularHomology n).map i)) : IsZero (relativeSingularHomology i (n + 1)) := by
  haveI := hm
  have h : relativeHomologyBoundary i n = 0 := (cancel_mono ((integralSingularHomology n).map i)).mp
    ((relativeHomologyBoundary_inclusion i n).trans (by simp))
  exact (relativeHomology_exact_at_relative i n).isZero_of_both_zeros (hX.eq_zero_of_src _) h

private def overlapFibreProjection : TopCat.of OverlapAmbient ⟶ TopCat.of ProjectiveFibre :=
  TopCat.ofHom ContinuousMap.snd

theorem overlapFibreProjection_homology_four_mono :
    Mono ((integralSingularHomology 4).map overlapFibreProjection) := by
  haveI : ContractibleSpace Complex.slitPlane :=
    slitPlane_starConvex.contractibleSpace ⟨1, Complex.one_mem_slitPlane⟩
  haveI : ContractibleSpace leftSlit := leftSlitHomeomorph.contractibleSpace
  haveI : ContractibleSpace rightSlit := rightSlitHomeomorph.contractibleSpace
  let U : Set OverlapAmbient := baseProductOpen leftSlit
  let V : Set OverlapAmbient := baseProductOpen rightSlit
  have hU : IsOpen U := (Complex.isOpen_slitPlane.preimage continuous_subtype_val).preimage continuous_fst
  have hV : IsOpen V := (Complex.isOpen_slitPlane.preimage continuous_subtype_val.neg).preimage continuous_fst
  have hUV : U ∪ V = univ := by
    change Prod.fst ⁻¹' leftSlit ∪ Prod.fst ⁻¹' rightSlit = univ
    rw [← preimage_union, slitBasesCover, preimage_univ]
  let I := subspaceInclusionOfLE (inter_subset_left : U ∩ V ⊆ U)
  let H := integralSingularHomology 4
  let P := baseProductProjection (B := ProjectiveFibre) leftSlit
  haveI : IsIso (H.map P) := baseProductProjection_homology_isIso leftSlit 4
  let a : NonzeroBase := ⟨Complex.I, Complex.I_ne_zero⟩
  have ha : a ∈ leftSlit ∩ rightSlit := by
    rw [slitBasesIntersection]
    left
    show 0 < Complex.I.im
    norm_num
  let s : TopCat.of ProjectiveFibre ⟶ TopCat.of (U ∩ V : Set OverlapAmbient) :=
    TopCat.ofHom ⟨fun w => ⟨(a, w), ha⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  have hsec : H.map s ≫ H.map I ≫ H.map P = 𝟙 _ := by
    rw [← H.map_comp, ← H.map_comp]
    exact H.map_id _
  have hI : Epi (H.map I) := by
    have h : H.map s ≫ H.map I = inv (H.map P) := by
      apply (cancel_mono (H.map P)).mp
      simp only [Category.assoc, hsec, IsIso.inv_hom_id]
    haveI : IsIso (H.map s ≫ H.map I) := h.symm ▸ inferInstance
    exact epi_of_epi (H.map s) (H.map I)
  have hrel : IsZero (relativeSingularHomology I 4) :=
    relative_isZero_of_epi_of_isZero I 3 hI slitOverlapHomology_isZero
  let j := subspaceInclusion V
  let t := relativeHomologyMap I j (subspaceInclusionOfLE inter_subset_right)
    (subspaceInclusion U) (by rfl) 4
  haveI : IsIso t := openCover_relativeInclusion_isIso U V hU hV hUV 4
  have hrel' : IsZero (relativeSingularHomology j 4) := hrel.of_iso (asIso t).symm
  have he : Epi (H.map j) :=
    ((ShortComplex.mk _ _ (inclusion_absoluteToRelative j 4)).exact_iff_epi (hrel'.eq_zero_of_tgt _)).mp
      (relativeHomology_exact_at_absolute j 4)
  have hi' : IsIso (H.map (j ≫ overlapFibreProjection)) :=
    baseProductProjection_homology_isIso rightSlit 4
  have hinj := (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ hi')
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  obtain ⟨x', hx⟩ := (ModuleCat.epi_iff_surjective _).mp he x
  obtain ⟨y', hy⟩ := (ModuleCat.epi_iff_surjective _).mp he y
  subst x y
  rw [H.map_comp] at hinj
  exact congrArg (H.map j) (hinj hxy)

/-- The ambient compact projective bundle has zero fifth integral homology.
The proof uses its actual two-chart cover and the fibre projection on the overlap. -/
theorem compactAmbientHomology_five_isZero :
    IsZero ((integralSingularHomology 5).obj ambientTop) := by
  let U : Set ambientTop := finiteAmbientOpen
  let V : Set ambientTop := infinityAmbientOpen
  let H := integralSingularHomology 4
  let I := subspaceInclusionOfLE (inter_subset_left : U ∩ V ⊆ U)
  let e : TopCat.of OverlapAmbient ≅ TopCat.of (U ∩ V : Set ambientTop) :=
    TopCat.isoOfHomeo ambientOverlapChart
  let P : TopCat.of U ⟶ TopCat.of ProjectiveFibre :=
    TopCat.ofHom (ContinuousMap.snd.comp ⟨finiteAmbientChart.symm, finiteAmbientChart.symm.continuous⟩)
  have hcomp : e.hom ≫ I ≫ P = overlapFibreProjection := by
    apply ConcreteCategory.hom_ext
    intro x
    let t : finiteAmbientOpen := ⟨ambientOverlapChart x, (ambientOverlapChart x).property.1⟩
    change (finiteAmbientChart.symm t).2 = x.2
    have ht : t = finiteAmbientChart (x.1.val, x.2) := Subtype.ext (ambientOverlapChart_finite x)
    rw [ht, Homeomorph.symm_apply_apply]
  have hm₀ : Mono (H.map e.hom ≫ H.map I ≫ H.map P) := by
    rw [← H.map_comp, ← H.map_comp, hcomp]
    exact overlapFibreProjection_homology_four_mono
  have hm : Mono (H.map I) := by
    have hj := (ModuleCat.mono_iff_injective _).mp hm₀
    have hs := (ModuleCat.epi_iff_surjective _).mp (show Epi (H.map e.hom) by infer_instance)
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y hxy
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg (H.map e.hom) (hj (congrArg (H.map P) hxy))
  have hCharts := ambientChartHomology_isZero 5 (by decide)
  have hr : IsZero (relativeSingularHomology I 5) :=
    relative_isZero_of_isZero_of_mono I 4 hCharts.1 hm
  let j := subspaceInclusion V
  have hCover : U ∪ V = univ := by
    change (↑(finiteAmbientOpen ⊔ infinityAmbientOpen) : Set ambientTop) = _
    rw [ambientOpenCover]
    rfl
  let t := relativeHomologyMap I j (subspaceInclusionOfLE inter_subset_right)
    (subspaceInclusion U) (by rfl) 5
  haveI : IsIso t :=
    openCover_relativeInclusion_isIso U V finiteAmbientOpen.isOpen infinityAmbientOpen.isOpen hCover 5
  have hr' : IsZero (relativeSingularHomology j 5) := hr.of_iso (asIso t).symm
  exact (relativeHomology_exact_at_absolute j 5).isZero_of_both_isZero hCharts.2 hr'

open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalScalarExtension.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalSingularChains.Cycles

/-- The fifth rational Betti group of the ambient witness vanishes. -/
theorem compactAmbientBetti_five_isZero :
    IsZero (Basic.singularCohomology (ModuleCat.of ℚ ℚ) ambientTop 5) := by
  have hZ : IsZero (rationalizeModules.obj ((integralSingularHomology 5).obj ambientTop)) :=
    rationalizeModules.map_isZero compactAmbientHomology_five_isZero
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.down ℕ) 5
  have hQ : IsZero ((Evaluation.singularScalarChains (R := ℚ) ambientTop).homology 5) := hZ.of_iso
    ((H.mapIso (rationalSingularChainsIso ambientTop)).symm ≪≫
      rationalizeHomologyIso (integralSingularChains.obj ambientTop) 5)
  let e := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) ambientTop 5
  rw [IsZero.iff_id_eq_zero]
  ext a
  change a = 0
  apply e.injective
  ext x
  have hx : x = 0 := by
    have h := hQ.eq_zero_of_src (𝟙 _)
    exact congrArg (fun f => f x) h
  rw [hx, map_zero, map_zero]

#print axioms ambientChartHomology_isZero
#print axioms overlapFibreProjection_homology_four_mono
#print axioms compactAmbientHomology_five_isZero
#print axioms compactAmbientBetti_five_isZero

end

end MumfordUpstream.CubicAmbientTopology
