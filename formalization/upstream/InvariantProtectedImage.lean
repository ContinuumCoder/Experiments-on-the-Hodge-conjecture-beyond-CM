import MumfordUpstream.InvariantProtectedProgram
import OAI.AlgebraicGeometry.Resolution.Blowups.ProtectedPatternGeometricInduction

/-! Protected embedded resolution follows an involution through the same control program. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Resolution.Blowups
open Smooth.ControlPrefix.Construction GlobalBlowup.Data.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev complexBase := OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation

/-- The protected smooth strict-image construction retains the regular
involution whenever its complete control program has a self-comparison. -/
theorem controlPrefix_exists_equivariant_smooth_protected_image
    {X Y : Scheme} {f : X ⟶ complexBase} {g : Y ⟶ complexBase}
    {J : X.IdealSheafData} {K : Y.IdealSheafData}
    (P : SmoothControlPrefix 1 X f J Y g K) (hK : K = ⊤) :
    ∀ [IsIntegral X] [IsLocallyNoetherian X] (_A : Presentation X f)
      (O : X.Opens) (Z : Scheme) [IsIntegral Z] [NoetherianSpace Z]
      (i : Z ⟶ O.toScheme) [IsClosedImmersion i],
      J.comap O.ι = i.ker → ProtectedPatternChart.Construction.ProtectedPatternProgramCover P O →
      ∀ (s : X ⟶ X) (d : Y ⟶ Y) (a : Z ⟶ Z), P.EtaleComparison P s d →
        s ≫ s = 𝟙 _ → (i ≫ O.ι) ≫ s = a ≫ (i ≫ O.ι) →
      ∃ (V : Scheme) (π : V ⟶ X) (q : Z ⟶ V) (t : V ⟶ V),
        Nonempty (Presentation V (π ≫ f)) ∧ IsProper π ∧ IsIso (π ∣_ O) ∧
        q ≫ π = i ≫ O.ι ∧ Smooth (q.imageι ≫ (π ≫ f)) ∧
        t ≫ π = π ≫ s ∧ t ≫ t = 𝟙 _ ∧ q ≫ t = a ≫ q := by
  induction P with
  | @stop X f hf J =>
      intro _ _ A O Z _ _ i _ hJ _ _ _ _ _ _ _
      have ht : i.ker = ⊤ := hJ.symm.trans (by rw [hK, Scheme.IdealSheafData.comap_top])
      let : IsEmpty Z := i.ker_eq_top_iff_isEmpty.mp ht
      exact isEmptyElim (Classical.choice (inferInstance : Nonempty Z))
  | @blowup X hX hNX f J C hC hb hp hs hbl Y g K tail ih =>
      intro _ _ A O Z hZ hNZ i hi hJ cover s d a hComp hSq hMark
      let : IsIntegral (J.comap O.ι).subscheme := by
        rw [hJ]
        exact Integral.SchemeImage.Construction.scheme_image_isIntegral i
      rcases ProtectedPatternHeadDichotomy.Construction.protected_pattern_head_center_dichotomy
        C hC hp hs hbl tail O cover with hwhole | hempty
      · let : Smooth (C.subschemeι ≫ f) := hs
        have hsm := Smooth.StrictImageOpenRestriction.Construction.schemeImage_smooth_of_closed_open_restriction
          i O.ι f C (hwhole.trans hJ)
        exact ⟨X,𝟙 X,i ≫ O.ι,s,⟨by simpa only [Category.id_comp] using A⟩,inferInstance,inferInstance,
          Category.comp_id _,by simpa only [Category.id_comp] using hsm,
          (Category.comp_id _).trans (Category.id_comp _).symm,hSq,hMark⟩
      · obtain ⟨hEtale,hOver,hInv,hCenter,hTail⟩ := hComp
        let : Etale s := hEtale
        let π := globalBlowupToBase C hC
        let s' := GlobalBlowup.SpecifiedMap.Construction.globalBlowupMapTo s C C hCenter hC hC
        have hs' : s' ≫ π = π ≫ s :=
          GlobalBlowup.SpecifiedMap.Construction.globalBlowupMapTo_over s C C hCenter hC hC
        have hSq' : s' ≫ s' = 𝟙 _ := by
          apply GlobalBlowup.Local.Construction.globalBlowup_hom_ext C hC π
            (GlobalBlowup.Nonzero.Construction.globalBlowup_totalIdeal_ne_bot C C hC hC)
          · rw [Category.assoc,hs',← Category.assoc,hs',Category.assoc,hSq,Category.comp_id]
          · exact Category.id_comp _
        let O' := π ⁻¹ᵁ O
        let ρ := π ∣_ O
        let : IsIso ρ :=
          ControlledIdealProtectedOpen.Construction.globalBlowup_isIso_on_open_of_comap_top C hC O hempty
        let i' := i ≫ inv ρ
        have hi' : (i' ≫ O'.ι) ≫ π = i ≫ O.ι := by
          rw [Category.assoc]
          rw [← morphismRestrict_ι, show i' = i ≫ inv ρ from rfl,Category.assoc,IsIso.inv_hom_id_assoc]
        have hCenterOpen : C.comap ((i ≫ O.ι) ≫ s) = ⊤ := by
          rw [Scheme.IdealSheafData.comap_comp,hCenter,Scheme.IdealSheafData.comap_comp,
            hempty,Scheme.IdealSheafData.comap_top]
        have hNonzero : C.comap ((i ≫ O.ι) ≫ s) ≠ ⊥ :=
          hCenterOpen.symm ▸ Integral.IdealSheafProducts.Construction.idealSheaf_top_ne_bot
        have hMark' : (i' ≫ O'.ι) ≫ s' = a ≫ (i' ≫ O'.ι) := by
          apply GlobalBlowup.Local.Construction.globalBlowup_hom_ext C hC _ hNonzero
          · rw [Category.assoc,hs',← Category.assoc,hi']
          · rw [Category.assoc,hi',hMark]
        have hJ' : (GlobalControlled.Ideal.Construction.globalBlowupControlledIdeal C J hC 1).comap O'.ι = i'.ker := by
          rw [ControlledIdealProtectedOpen.Construction.globalBlowupControlledIdeal_restrict_of_comap_top
            C J hC 1 O hempty,hJ]
          have he := Locally.ClosedImageRestriction.Construction.kernel_comap_of_comp_open i' ρ
          simpa only [i',Category.assoc,IsIso.inv_hom_id,Category.comp_id] using he
        obtain ⟨cover'⟩ := ProtectedPatternChartStep.Construction.exists_protected_pattern_cover_after_empty_step
          C hC hp hs hbl tail O hempty cover
        obtain ⟨V,p,q,t,⟨Q⟩,hpV,hpO,hq,hsm,ht,hSqV,hSign⟩ :=
          ih hK (GlobalBlowup.Projectivity.Construction.globalBlowupProjectivePresentation A C hC)
            O' Z i' hJ' cover' s' d a hTail hSq' hMark'
        let : IsProper p := hpV
        let : IsIso (p ∣_ O') := hpO
        refine ⟨V,p ≫ π,q,t,⟨?_⟩,inferInstance,?_,?_,?_,?_,hSqV,hSign⟩
        · simpa only [Category.assoc] using Q
        · exact (morphismRestrict_comp p π O).symm ▸
            (inferInstance : IsIso ((p ∣_ O') ≫ (π ∣_ O)))
        · rw [← Category.assoc,hq,hi']
        · simpa only [Category.assoc] using hsm
        · rw [← Category.assoc t,ht,Category.assoc,hs',← Category.assoc]

/-- Equivariant protected embedded resolution in a smooth projective
ambient scheme, carrying the prescribed action on the marked open. -/
theorem exists_projective_equivariant_smooth_protected_image
    {X Z : Scheme} [IsIntegral X] [IsIntegral Z] [NoetherianSpace Z]
    (f : X ⟶ complexBase) [Smooth f] (A : Presentation X f)
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i.ker ≠ ⊥)
    (O : X.Opens) [Nonempty (i ⁻¹ᵁ O).toScheme] [Smooth ((i ⁻¹ᵁ O).ι ≫ (i ≫ f))]
    (s : X ⟶ X) [Etale s] (hOver : s ≫ f = f) (hSq : s ≫ s = 𝟙 _)
    (hInv : i.ker.comap s = i.ker) (a : (i ⁻¹ᵁ O).toScheme ⟶ (i ⁻¹ᵁ O).toScheme)
    (hMark : ((i ⁻¹ᵁ O).ι ≫ i) ≫ s = a ≫ ((i ⁻¹ᵁ O).ι ≫ i)) :
    ∃ (V : Scheme) (π : V ⟶ X) (q : (i ⁻¹ᵁ O).toScheme ⟶ V) (t : V ⟶ V),
      Nonempty (Presentation V (π ≫ f)) ∧ IsProper π ∧ IsIso (π ∣_ O) ∧
      q ≫ π = (i ⁻¹ᵁ O).ι ≫ i ∧ Smooth (q.imageι ≫ (π ≫ f)) ∧
      t ≫ π = π ≫ s ∧ t ≫ t = 𝟙 _ ∧ q ≫ t = a ≫ q := by
  let : AlgebraicGeometry.IsNoetherian X := A.isNoetherian
  let Z₀ := (i ⁻¹ᵁ O).toScheme
  let i₀ := i ∣_ O
  let : IsIntegral Z₀ := isIntegral_of_isOpenImmersion (i ⁻¹ᵁ O).ι
  let : Nonempty O := by
    obtain ⟨z⟩ := ‹Nonempty (i ⁻¹ᵁ O).toScheme›
    exact ⟨i₀ z⟩
  have hker : i.ker.comap O.ι = i₀.ker :=
    ClosedCarrierCenters.Construction.kernel_comap_of_closed_pullback i i₀ (i ⁻¹ᵁ O).ι O.ι
      (isPullback_morphismRestrict i O)
  have hGround : i₀ ≫ (O.ι ≫ f) = (i ⁻¹ᵁ O).ι ≫ (i ≫ f) := by
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc]
  let : Smooth (i₀ ≫ (O.ι ≫ f)) := hGround.symm ▸ inferInstance
  let : Smooth ((i.ker.comap O.ι).subschemeι ≫ (O.ι ≫ f)) := by
    rw [hker]
    change Smooth (i₀.imageι ≫ (O.ι ≫ f))
    have hImage : i₀.imageι = inv i₀.toImage ≫ i₀ :=
      ((IsIso.inv_comp_eq i₀.toImage).mpr i₀.toImage_imageι.symm).symm
    rw [hImage,Category.assoc]
    infer_instance
  obtain ⟨Y,g,K,P,hK,⟨cover⟩,hComp⟩ :=
    exists_comparable_control_one_with_protected_patterns f i.ker hi O
  obtain ⟨d,hd⟩ := hComp s hOver hInv
  have hMarked : (i₀ ≫ O.ι) ≫ s = a ≫ (i₀ ≫ O.ι) := by
    simpa only [i₀,morphismRestrict_ι] using hMark
  obtain ⟨V,π,q,t,hP,hProper,hOpen,hq,hSmooth,ht,htSq,hqSign⟩ :=
    controlPrefix_exists_equivariant_smooth_protected_image P hK A O Z₀ i₀ hker cover s d a hd hSq hMarked
  exact ⟨V,π,q,t,hP,hProper,hOpen,hq.trans (morphismRestrict_ι i O),hSmooth,ht,htSq,hqSign⟩

#print axioms controlPrefix_exists_equivariant_smooth_protected_image
#print axioms exists_projective_equivariant_smooth_protected_image

end
end MumfordUpstream
