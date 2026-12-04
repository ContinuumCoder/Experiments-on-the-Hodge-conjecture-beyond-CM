import MumfordUpstream.CubicProjectiveAffineBaseChange

/-! The polynomial projective bundle commutes with coefficient base
change on the actual schemes. -/

namespace MumfordUpstream.CubicProjectiveBaseTransition

open AlgebraicGeometry CategoryTheory Limits Graded MvPolynomial HomogeneousLocalization
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private abbrev f := algebraMap R S
private abbrev X₀ := Proj (gradedCoordinates R)
private abbrev X₁ := Proj (gradedCoordinates S)
private abbrev b := Spec.map (CommRingCat.ofHom (f R S))
private abbrev p := projectiveStructure R
private abbrev q := projectiveStructure S
private abbrev c := coefficientProjectiveMap (f R S)
private abbrev T := pullback (p R) (b R S)
private abbrev π := pullback.fst (p R) (b R S)
private abbrev η := pullback.snd (p R) (b R S)
private abbrev γ := pullback.lift (c R S) (q S) (coefficientProjectiveMap_over (f R S))

private abbrev x (i : Fin 5) : MvPolynomial (Fin 5) R := X i
private abbrev hx (i : Fin 5) := X_mem_homogeneousSubmodule_one R i
private abbrev x' (i : Fin 5) := coefficientGraded (f R S) (x R i)
private abbrev hx' (i : Fin 5) := (coefficientGraded (f R S)).map_mem (hx R i)
private abbrev v (i : Fin 5) := Proj.awayι (gradedCoordinates R) (x R i) (hx R i) one_pos
private abbrev v' (i : Fin 5) := Proj.awayι (gradedCoordinates S) (x' R S i) (hx' R S i) one_pos
private abbrev α (i : Fin 5) := Spec.map (CommRingCat.ofHom (Away.map (coefficientGraded (f R S)) (x R i)))
private abbrev U (i : Fin 5) : (T R S).Opens := π R S ⁻¹ᵁ (v R i).opensRange

private theorem chart_comparison (i : Fin 5) :
    IsPullback (α R S i) (v' R S i ≫ γ R S) (v R i) (π R S) := by
  have hC : α R S i ≫ v R i = (v' R S i ≫ γ R S) ≫ π R S := by
    rw [Category.assoc, pullback.lift_fst]
    exact (Proj.awayι_comp_map _ _ one_pos _ (hx R i)).symm
  have hOuter : IsPullback (α R S i) ((v' R S i ≫ γ R S) ≫ η R S)
      (v R i ≫ p R) (b R S) := by
    rw [Category.assoc, pullback.lift_snd]
    exact coefficientProjectiveAffineChart_isPullback i
  exact hOuter.of_bot hC (IsPullback.of_hasPullback _ _)

private theorem chart_comparison_opensRange (i : Fin 5) :
    letI : IsOpenImmersion (v' R S i ≫ γ R S) :=
      MorphismProperty.of_isPullback (chart_comparison R S i) inferInstance
    (v' R S i ≫ γ R S).opensRange = U R S i := by
  letI : IsOpenImmersion (v' R S i ≫ γ R S) :=
    MorphismProperty.of_isPullback (chart_comparison R S i) inferInstance
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (chart_comparison R S i) (⊤ : (Spec (.of (Away (gradedCoordinates R) (x R i)))).Opens)
  simpa only [U, Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using h

private theorem comparison_preimage_chart (i : Fin 5) :
    γ R S ⁻¹ᵁ U R S i = (v' R S i).opensRange := by
  rw [U, ← Scheme.Hom.comp_preimage, pullback.lift_fst, Proj.opensRange_awayι,
    Proj.opensRange_awayι]
  exact Proj.map_preimage_basicOpen _ _ _

private theorem comparison_restrict_isIso (i : Fin 5) :
    IsIso ((γ R S) ∣_ U R S i) := by
  let γ' := γ R S
  let vS := v' R S i
  let V := U R S i
  letI : IsOpenImmersion (vS ≫ γ') :=
    MorphismProperty.of_isPullback (chart_comparison R S i) inferInstance
  let e := IsOpenImmersion.isoOfRangeEq vS (γ' ⁻¹ᵁ V).ι (by
    change Set.range vS = Set.range (γ' ⁻¹ᵁ V).ι
    rw [← Scheme.Hom.coe_opensRange vS, ← Scheme.Hom.coe_opensRange (γ' ⁻¹ᵁ V).ι,
      (γ' ⁻¹ᵁ V).opensRange_ι, comparison_preimage_chart])
  let d := IsOpenImmersion.isoOfRangeEq (vS ≫ γ') V.ι (by
    change Set.range (vS ≫ γ') = Set.range V.ι
    rw [← Scheme.Hom.coe_opensRange (vS ≫ γ'), ← Scheme.Hom.coe_opensRange V.ι,
      V.opensRange_ι, chart_comparison_opensRange])
  have he : e.hom ≫ (γ' ⁻¹ᵁ V).ι = vS := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hd : d.hom ≫ V.ι = vS ≫ γ' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h : e.hom ≫ (γ' ∣_ V) = d.hom := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, he, hd]
  have hγ : (γ' ∣_ V) = e.inv ≫ d.hom := by
    calc
      _ = e.inv ≫ e.hom ≫ (γ' ∣_ V) := (e.inv_hom_id_assoc _).symm
      _ = _ := congrArg (e.inv ≫ ·) h
  rw [hγ]
  infer_instance

private theorem comparison_charts_cover : (⨆ i, U R S i) = ⊤ := by
  unfold U
  rw [← Scheme.Hom.preimage_iSup]
  simp only [Proj.opensRange_awayι]
  rw [MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top, Scheme.Hom.preimage_top]

/-- Polynomial projective space is Cartesian over any change of its
coefficient ring. -/
theorem coefficientProjectiveMap_isPullback :
    IsPullback (c R S) (q S) (p R) (b R S) := by
  letI : IsOpenImmersion (γ R S) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsOpenImmersion)
      (U R S) (comparison_charts_cover R S) ?_
    intro i
    letI := comparison_restrict_isIso R S i
    infer_instance
  have ht : (γ R S).opensRange = ⊤ := by
    apply top_unique
    intro t _
    have hh : t ∈ ⨆ i, U R S i := comparison_charts_cover R S ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hh
    obtain ⟨u, hu⟩ := (chart_comparison_opensRange R S i).symm ▸ hi
    exact ⟨v' R S i u, hu⟩
  letI : IsIso (γ R S) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ ht
  exact IsPullback.of_iso_pullback ⟨coefficientProjectiveMap_over (f R S)⟩ (asIso (γ R S))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

#print axioms coefficientProjectiveMap_isPullback

end

end MumfordUpstream.CubicProjectiveBaseTransition
