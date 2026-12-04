import MumfordUpstream.GaussianSmoothParameterFamily

/-! One principal smooth parameter open for a finite collection of
smooth projective strata. Non-dominant strata disappear on this open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial Set TopologicalSpace
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev B := compactPeriodParameterLine
private abbrev Variety := OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

theorem smooth_restrict_le {X Y : Scheme} (f : X ⟶ Y) {U V : Y.Opens}
    (h : U ≤ V) (smooth : Smooth (f ∣_ V)) : Smooth (f ∣_ U) := by
  let r := V.ι ⁻¹ᵁ U
  have he : V.ι ''ᵁ r = U := by
    change V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  apply (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
    (morphismRestrictRestrict f V r ≪≫ morphismRestrictEq f he)).mp
  exact MorphismProperty.of_isPullback (P := @Smooth)
    (isPullback_morphismRestrict (f ∣_ V) r).flip smooth

private theorem exists_principal_range_le (U : B.left.Opens)
    (hU : ∃ x : Spec (.of ℂ[X]), finiteParameterChartOver.left x ∈ U) :
    ∃ g : ℂ[X], g ≠ 0 ∧ X ∣ g ∧ (gaussianPrincipalParameterOpen g).opensRange ≤ U := by
  let j : Spec (.of ℂ[X]) ⟶ B.left := finiteParameterChartOver.left
  obtain ⟨x,hx⟩ := hU
  have hx' : x ∈ j ⁻¹ᵁ U := hx
  have hOpen : IsOpen ({x : PrimeSpectrum ℂ[X] | x ∈ j ⁻¹ᵁ U} : Set (PrimeSpectrum ℂ[X])) :=
    (j ⁻¹ᵁ U).2
  obtain ⟨_,⟨_,⟨d,rfl⟩,rfl⟩,hd,hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ {x : PrimeSpectrum ℂ[X] | x ∈ j ⁻¹ᵁ U} from hx') hOpen
  have hd₀ : d ≠ 0 := by rintro rfl; simp at hd
  refine ⟨d * X, mul_ne_zero hd₀ X_ne_zero, ⟨d,mul_comm _ _⟩,?_⟩
  change Set.range (gaussianPrincipalParameterOpen (d * X)) ⊆ U
  rw [gaussianPrincipalParameterOpen_range]
  rintro _ ⟨z,hz,rfl⟩
  exact hsub ((PrimeSpectrum.basicOpen_mul_le_left d X) hz)

/-- Restrict a finite collection, such as all the strata of a simple
normal crossing boundary, to one principal open in the original finite
parameter. Dominant strata have smooth proper restrictions, and the
image of every non-dominant stratum avoids the entire open. -/
theorem exists_commonSmoothProperPrincipalOpen
    [IrreducibleSpace B.left] {I : Type} [Finite I]
    (genericSmoothness : GenericSmoothnessOverComplexProjectiveLine)
    (W : I → Variety) (f : ∀ i, (W i).toOver ⟶ B) :
    ∃ (g : ℂ[X]) (_ : g ≠ 0) (_ : X ∣ g),
      let U := (gaussianPrincipalParameterOpen g).opensRange
      ∀ i, IsProper ((f i).left ∣_ U) ∧
        (DenseRange (f i).left → Smooth ((f i).left ∣_ U)) ∧
        (¬ DenseRange (f i).left → Disjoint (Set.range (f i).left) (U : Set B.left)) := by
  classical
  let j : Spec (.of ℂ[X]) ⟶ B.left := finiteParameterChartOver.left
  let : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let x₀ : Spec (.of ℂ[X]) := affineComplexPoints.toPrimeSpectrum (Polynomial.aeval 0)
  have hz : ∀ i, ∃ U : B.left.Opens, (∃ x : B.left, x ∈ U) ∧
      (DenseRange (f i).left → Smooth ((f i).left ∣_ U)) ∧
      (¬ DenseRange (f i).left → Disjoint (Set.range (f i).left) (U : Set B.left)) := by
    intro i
    by_cases hi : DenseRange (f i).left
    · obtain ⟨U,_,hU,hS⟩ := genericSmoothness (W i) (f i) hi j.opensRange
        ⟨j x₀,Set.mem_range_self x₀⟩
      exact ⟨U,hU,fun _ => hS,fun h => (h hi).elim⟩
    · let V : B.left.Opens := ⟨(closure (Set.range (f i).left))ᶜ,isClosed_closure.isOpen_compl⟩
      have hV : (V : Set B.left).Nonempty := by
        have h : closure (Set.range (f i).left) ≠ Set.univ := by
          intro he
          exact hi (dense_iff_closure_eq.mpr he)
        exact Set.nonempty_compl.mpr h
      exact ⟨V,hV, fun h => (hi h).elim,
        fun _ => disjoint_left.mpr fun x hx hy => hy (subset_closure hx)⟩
  choose U hU hSm hV using hz
  let U₀ : B.left.Opens := ⟨⋂ i, (U i : Set B.left), isOpen_iInter_of_finite fun i => (U i).2⟩
  have hη (V : B.left.Opens) (hV : (V : Set B.left).Nonempty) : genericPoint B.left ∈ V :=
    ((genericPoint_spec B.left).mem_open_set_iff V.2).mpr (by simpa using hV)
  have h₀ : genericPoint B.left ∈ U₀ :=
    Set.mem_iInter.mpr fun i => hη (U i) (hU i)
  have hJ : genericPoint B.left ∈ j.opensRange := hη j.opensRange ⟨j x₀,Set.mem_range_self x₀⟩
  obtain ⟨z,hz⟩ := hJ
  obtain ⟨g,hg,hX,hgU⟩ := exists_principal_range_le U₀ ⟨z,hz.symm ▸ h₀⟩
  refine ⟨g,hg,hX,fun i => ?_⟩
  let Vg := (gaussianPrincipalParameterOpen g).opensRange
  have hLe : Vg ≤ U i := fun x hx => Set.mem_iInter.mp (hgU hx) i
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have : IsProper ((f i).left ≫ B.hom) := (f i).w.symm ▸ (W i).presentation.isProper
  have hProper : IsProper (f i).left := IsProper.of_comp (f i).left B.hom
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict (f i).left Vg).flip hProper,
    fun hi => smooth_restrict_le (f i).left hLe (hSm i hi),
    fun hi => (hV i hi).mono_right hLe⟩

#print axioms exists_commonSmoothProperPrincipalOpen

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
