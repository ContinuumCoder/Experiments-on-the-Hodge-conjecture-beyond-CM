import MumfordUpstream.CubicIntrinsicIHRelativeDeck
import MumfordUpstream.CubicRelativePointCoefficients
import MumfordUpstream.ResolutionOpenCohomologyLift
import MumfordUpstream.RelativeTripleLift
import MumfordUpstream.FiniteDeckEigenspaceLift

/-! Local vanishing of the intrinsic intersection class near the two
omitted singular points, in ordinary rational relative cohomology. -/

namespace MumfordUpstream.CubicResolutionPunctureLift

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicIntrinsicIHRelativeDeck
open MumfordUpstream.CubicRelativePointSigns
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev A := ambientTop
private abbrev O : Set A := ambientComplement
private abbrev P := relativeCohomologyPresheaf Q A O 6
private abbrev localRestriction (W : Opens A) :=
  relativeSingularCohomologyMap Q W.inclusion' (A := fun x => x.val ∈ O) (B := O)
    (fun _ hx => hx) 6

private theorem top_inv_restrict (W : Opens A) :
    (relativeCohomologyPresheafTopIso Q A O 6).inv ≫
        P.map (homOfLE (le_top : W ≤ ⊤)).op =
      relativeSingularCohomologyMap Q W.inclusion' (fun _ hx => hx) 6 := by
  let g := (Opens.inclusionTopIso A).hom
  let f := (Opens.toTopCat A).map (homOfLE (le_top : W ≤ ⊤))
  change relativeSingularCohomologyMap Q g (fun _ hx => hx) 6 ≫
      relativeSingularCohomologyMap Q f (fun _ hx => hx) 6 = _
  rw [relativeSingularCohomologyMap_comp]
  have h : f ≫ g = W.inclusion' := by
    apply TopCat.ext
    intro x
    rfl
  cases h
  rfl

/-- Each intrinsic fourth intersection class has an ordinary relative
representative that is zero on an open neighbourhood of each of the two
actual singular points. -/
theorem compactIntrinsicIH4_relative_zero_neighborhood
    (x : compactWitnessIH4) (i : Fin 2) :
    ∃ W : Opens A, compactWitnessAmbientSingularPoint i ∈ W ∧
      relativeSingularCohomologyMap Q W.inclusion' (fun _ hx => hx) 6
        (compactIntrinsicIH4RelativeGermKernelEquiv x).val = 0 := by
  let a := compactIntrinsicIH4RelativeGermKernelEquiv x
  have ha : compactRelativePointGerm i 6 a.val = 0 :=
    congrFun (LinearMap.mem_ker.mp a.property) i
  obtain ⟨W, hW, f, hf⟩ := rationalGerm_zero_neighborhood i 6 a.val ha
  have he : f = homOfLE (le_top : W ≤ ⊤) := Subsingleton.elim _ _
  rw [he] at hf
  refine ⟨W, hW, ?_⟩
  rw [← top_inv_restrict W]
  exact hf

private theorem localRestriction_zero_of_le {U V : Opens A} (h : U ≤ V)
    (x : relativeSingularCohomology Q A O 6) (hx : localRestriction V x = 0) :
    localRestriction U x = 0 := by
  let i : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom (ContinuousMap.inclusion h)
  have hc := relativeSingularCohomologyMap_comp Q i V.inclusion'
    (A := fun y => y.val ∈ O) (B := fun y => y.val ∈ O) (C := O)
    (fun _ hy => hy) (fun _ hy => hy) 6
  have e := ConcreteCategory.congr_hom hc x
  change (localRestriction V ≫ relativeSingularCohomologyMap Q i (fun _ hy => hy) 6) x =
    localRestriction U x at e
  simpa only [ConcreteCategory.comp_apply, hx, map_zero] using e.symm

/-- The two neighbourhoods on which the native relative intersection class
vanishes can be chosen disjoint. -/
theorem compactIntrinsicIH4_relative_zero_disjoint_neighborhoods
    (x : compactWitnessIH4) :
    ∃ U V : Opens A, Disjoint U V ∧
      compactWitnessAmbientSingularPoint 0 ∈ U ∧ compactWitnessAmbientSingularPoint 1 ∈ V ∧
      localRestriction U (compactIntrinsicIH4RelativeGermKernelEquiv x).val = 0 ∧
      localRestriction V (compactIntrinsicIH4RelativeGermKernelEquiv x).val = 0 := by
  let : T2Space A := compactAmbient_t2Space
  have hne : compactWitnessAmbientSingularPoint 0 ≠ compactWitnessAmbientSingularPoint 1 := by
    intro he
    exact compactWitnessPoints_ne (witnessInclusion_injective he)
  obtain ⟨U₀,hU₀,z₀⟩ := compactIntrinsicIH4_relative_zero_neighborhood x 0
  obtain ⟨V₀,hV₀,z₁⟩ := compactIntrinsicIH4_relative_zero_neighborhood x 1
  obtain ⟨S,T,hS,hT,hmS,hmT,hST⟩ := t2_separation hne
  let U := U₀ ⊓ (⟨S,hS⟩ : Opens A)
  let V := V₀ ⊓ (⟨T,hT⟩ : Opens A)
  have hdisj : Disjoint (⟨S,hS⟩ : Opens A) (⟨T,hT⟩ : Opens A) := by
    rw [disjoint_iff]
    ext y
    exact ⟨fun hy => Set.disjoint_left.mp hST hy.1 hy.2, False.elim⟩
  exact ⟨U,V,hdisj.mono inf_le_right inf_le_right,⟨hU₀,hmS⟩,⟨hV₀,hmT⟩,
    localRestriction_zero_of_le inf_le_left _ z₀, localRestriction_zero_of_le inf_le_left _ z₁⟩

/-- On an ambient modification, the pulled back intrinsic class lifts to
relative cohomology supported on the strict transform, provided the points
added to the complement all lie over the two singular points. -/
theorem compactIntrinsicIH4_relative_lift_to_modification
    {Y : TopCat.{0}} (ρ : Y ⟶ A) (B : Opens Y)
    (hB : ρ ⁻¹' O ⊆ (B : Set Y))
    (hExceptional : ∀ y ∈ B, ρ y ∉ O → ∃ i, ρ y = compactWitnessAmbientSingularPoint i)
    (x : compactWitnessIH4) :
    ∃ y : relativeSingularCohomology Q Y B 6,
      relativeSingularCohomologyMap Q (𝟙 Y) (A := ρ ⁻¹' O) (B := B) (fun _ hy => hB hy) 6 y =
        relativeSingularCohomologyMap Q ρ (A := ρ ⁻¹' O) (B := O) (fun _ hy => hy) 6
          (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  obtain ⟨U,V,hUV,hU,hV,hxU,hxV⟩ := compactIntrinsicIH4_relative_zero_disjoint_neighborhoods x
  let a := (compactIntrinsicIH4RelativeGermKernelEquiv x).val
  let aρ := relativeSingularCohomologyMap Q ρ (A := ρ ⁻¹' O) (B := O) (fun _ hy => hy) 6 a
  have ha (W : Opens A) (hz : localRestriction W a = 0) :
      relativeSingularCohomologyMap Q (subspaceInclusion Y (ρ ⁻¹' (W : Set A)))
        (A := (subspaceInclusion Y (ρ ⁻¹' (W : Set A))) ⁻¹' (ρ ⁻¹' O))
        (B := ρ ⁻¹' O) (fun _ hy => hy) 6 aρ = 0 := by
    let l := subspaceInclusion Y (ρ ⁻¹' (W : Set A))
    let f := subspaceMap ρ (A := ρ ⁻¹' (W : Set A)) (B := W) (fun _ hy => hy)
    let j := W.inclusion'
    let e := relativeSingularCohomologyMap Q f
      (A := l ⁻¹' (ρ ⁻¹' O)) (B := j ⁻¹' O) (fun _ hy => hy) 6
    have hc := relativeSingularCohomologyMap_comp Q l ρ
      (A := l ⁻¹' (ρ ⁻¹' O)) (B := ρ ⁻¹' O) (C := O) (fun _ hy => hy) (fun _ hy => hy) 6
    have hd := relativeSingularCohomologyMap_comp Q f j
      (A := l ⁻¹' (ρ ⁻¹' O)) (B := j ⁻¹' O) (C := O) (fun _ hy => hy) (fun _ hy => hy) 6
    have he : _ ≫ _ = localRestriction W ≫ e := hc.trans hd.symm
    have h := ConcreteCategory.congr_hom he a
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz, map_zero] at h
  have hUVo : Disjoint (ρ ⁻¹' (U : Set A)) (ρ ⁻¹' (V : Set A)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h : ρ z ∈ U ⊓ V := ⟨hz,hz'⟩
    exact show ρ z ∈ (⊥ : Opens A) from (disjoint_iff.mp hUV) ▸ h
  have hcover : (B : Set Y) ⊆ ((ρ ⁻¹' (U : Set A)) ∪ (ρ ⁻¹' (V : Set A))) ∪ (ρ ⁻¹' O) := by
    intro y hy
    by_cases hy' : ρ y ∈ O
    · exact Or.inr hy'
    · obtain ⟨i,hi⟩ := hExceptional y hy hy'
      left
      fin_cases i
      · exact Or.inl (show ρ y ∈ U from hi.symm ▸ hU)
      · exact Or.inr (show ρ y ∈ V from hi.symm ▸ hV)
  exact MumfordUpstream.RelativeTripleLift.relativeClass_lift_of_disjoint_opens Y hB
    (ambientComplement.isOpen.preimage ρ.hom.continuous) B.isOpen
    (U.isOpen.preimage ρ.hom.continuous) (V.isOpen.preimage ρ.hom.continuous)
    hUVo hcover 6 aρ (ha U hxU) (ha V hxV)

/-- If the modification and the enlarged open carry the covering
involution, the lift of an odd class may be chosen odd over the rationals. -/
theorem compactIntrinsicIH4_relative_odd_lift_to_modification
    {Y : TopCat.{0}} (ρ : Y ⟶ A) (B : Opens Y)
    (hB : ρ ⁻¹' O ⊆ (B : Set Y))
    (hExceptional : ∀ y ∈ B, ρ y ∉ O → ∃ i, ρ y = compactWitnessAmbientSingularPoint i)
    (δ : Y ⟶ Y) (hδ : δ ≫ δ = 𝟙 Y)
    (hδA : Set.MapsTo δ (ρ ⁻¹' O) (ρ ⁻¹' O)) (hδB : Set.MapsTo δ (B : Set Y) (B : Set Y))
    (x : compactWitnessIH4) :
    let a := relativeSingularCohomologyMap Q ρ (A := ρ ⁻¹' O) (B := O) (fun _ hy => hy) 6
      (compactIntrinsicIH4RelativeGermKernelEquiv x).val
    relativeSingularCohomologyMap Q δ hδA 6 a = -a →
    ∃ y : relativeSingularCohomology Q Y B 6,
      relativeSingularCohomologyMap Q δ hδB 6 y = -y ∧
        relativeSingularCohomologyMap Q (𝟙 Y) (A := ρ ⁻¹' O) (B := B) (fun _ hy => hB hy) 6 y = a := by
  dsimp only
  intro hOdd
  let a := relativeSingularCohomologyMap Q ρ (A := ρ ⁻¹' O) (B := O) (fun _ hy => hy) 6
    (compactIntrinsicIH4RelativeGermKernelEquiv x).val
  let T := relativeSingularCohomologyMap Q δ hδB 6
  let S := relativeSingularCohomologyMap Q δ hδA 6
  let L := relativeSingularCohomologyMap Q (𝟙 Y) (A := ρ ⁻¹' O) (B := B) (fun _ hy => hB hy) 6
  have hT : T.hom ^ 2 = 1 := by
    have he : T ≫ T = 𝟙 _ := by
      dsimp only [T]
      rw [relativeSingularCohomologyMap_comp]
      have hh (f g : Y ⟶ Y) (h : f = g)
          (hf : Set.MapsTo f (B : Set Y) B) (hg : Set.MapsTo g (B : Set Y) B) :
          relativeSingularCohomologyMap Q f hf 6 = relativeSingularCohomologyMap Q g hg 6 := by
        subst g
        rfl
      exact (hh _ _ hδ _ (fun _ hy => hy)).trans (relativeSingularCohomologyMap_id Q Y B 6)
    rw [pow_two]
    exact congrArg ModuleCat.Hom.hom he
  have hNat : L.hom.comp T.hom = S.hom.comp L.hom := by
    have he : T ≫ L = L ≫ S := by
      dsimp only [T, S, L]
      rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
      rfl
    exact congrArg ModuleCat.Hom.hom he
  have hz : a ∈ L.hom.range := LinearMap.mem_range.mpr
    (compactIntrinsicIH4_relative_lift_to_modification ρ B hB hExceptional x)
  have hh : S.hom a = (-1 : ℚ) • a := hOdd.trans (neg_one_smul ℚ a).symm
  obtain ⟨y,hy,hyL⟩ := MumfordUpstream.FiniteDeckEigenspaceLift.exists_lift_eigen
    L.hom T.hom S.hom 2 (by decide) hT hNat (-1 : ℚ) (by norm_num) hz hh
  exact ⟨y,hy.trans (neg_one_smul ℚ y),hyL⟩

#print axioms compactIntrinsicIH4_relative_zero_neighborhood
#print axioms compactIntrinsicIH4_relative_zero_disjoint_neighborhoods
#print axioms compactIntrinsicIH4_relative_lift_to_modification
#print axioms compactIntrinsicIH4_relative_odd_lift_to_modification

end
end MumfordUpstream.CubicResolutionPunctureLift
