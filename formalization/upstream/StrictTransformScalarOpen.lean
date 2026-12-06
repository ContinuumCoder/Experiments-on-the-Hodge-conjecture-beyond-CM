import MumfordUpstream.StrictTransformOutside
import MumfordUpstream.OpenImmersionScalarFibre
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing

/-! The scalar strict transform and the original scalar divisor
have the same marked open away from the modification. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {U V X Y S B : Scheme.{0}} (M : OpenModification X) (d : Y ⟶ X) (s : X ⟶ S)
  [IsClosedImmersion d] [QuasiCompact (strictTransformParameter M.toBase d M.outside)]

private abbrev Z := strictTransformScheme M.toBase d M.outside
private abbrev j := strictTransformInclusion M.toBase d M.outside
private abbrev π := j M d ≫ (M.toBase ≫ s)
private abbrev R := j M d ⁻¹ᵁ (M.toBase ⁻¹ᵁ M.outside)

theorem strictTransform_markedOpen_cancel {T : Scheme.{0}} (a b : T ⟶ Z M d)
    (ha : Set.range a ⊆ R M d) (hb : Set.range b ⊆ R M d)
    (h : a ≫ j M d ≫ M.toBase = b ≫ j M d ≫ M.toBase) : a = b := by
  obtain ⟨f,H⟩ := strictTransform_outside_isPullback M d
  let : IsOpenImmersion f := MorphismProperty.of_isPullback H.flip inferInstance
  have hf : f.opensRange = R M d := by
    rw [opensRange_of_open_pullback _ _ _ _ H,← M.outsideInclusion_preimage,M.outside.opensRange_ι]
  have hr : Set.range f = (R M d : Set (Z M d)) := congrArg SetLike.coe hf
  have hra : Set.range a ⊆ Set.range f := by
    exact hr.symm ▸ ha
  have hrb : Set.range b ⊆ Set.range f := by
    exact hr.symm ▸ hb
  let a' := IsOpenImmersion.lift f a hra
  let b' := IsOpenImmersion.lift f b hrb
  have ha' : a' ≫ f = a := IsOpenImmersion.lift_fac _ _ _
  have hb' : b' ≫ f = b := IsOpenImmersion.lift_fac _ _ _
  have hfm : f ≫ j M d ≫ M.toBase = pullback.snd M.outside.ι d ≫ d := by
    have hOut : M.outsideInclusion ≫ M.toBase = M.outside.ι := M.modelInclusion_toBase true
    rw [← Category.assoc f,H.w,Category.assoc,hOut]
    exact pullback.condition
  have hab : a' = b' := by
    apply (cancel_mono (pullback.snd M.outside.ι d ≫ d)).mp
    rw [← hfm,← Category.assoc a',← Category.assoc b',ha',hb']
    exact h
  exact ha'.symm.trans (hab ▸ hb')

theorem exists_scalarStrictTransform_markedOpen
    (p : B ⟶ S) (a : V ⟶ Y) (v : V ⟶ B) (P : IsPullback a v (d ≫ s) p)
    (i : U ⟶ V) [IsOpenImmersion i] (hi : i.opensRange = a ⁻¹ᵁ (d ⁻¹ᵁ M.outside)) :
    ∃ k : U ⟶ pullback (π M d s) p, ∃ hk : IsOpenImmersion k,
      letI := hk
      k.opensRange = pullback.fst (π M d s) p ⁻¹ᵁ R M d ∧
      k ≫ pullback.snd (π M d s) p = i ≫ v ∧
      k ≫ pullback.fst (π M d s) p ≫ j M d ≫ M.toBase = i ≫ a ≫ d := by
  let T := pullback M.outside.ι d
  let b : T ⟶ Y := pullback.snd _ _
  let c : T ⟶ M.outside.toScheme := pullback.fst _ _
  obtain ⟨f,H⟩ := strictTransform_outside_isPullback M d
  let : IsOpenImmersion f := MorphismProperty.of_isPullback H.flip inferInstance
  have hf : f.opensRange = R M d := by
    rw [opensRange_of_open_pullback _ _ _ _ H,← M.outsideInclusion_preimage,M.outside.opensRange_ι]
  have hb : b.opensRange = d ⁻¹ᵁ M.outside := by
    apply TopologicalSpace.Opens.ext
    change Set.range (pullback.snd M.outside.ι d) = _
    rw [Scheme.Pullback.range_snd]
    change d ⁻¹' Set.range M.outside.ι = d ⁻¹' (M.outside : Set X)
    rw [← Scheme.Hom.coe_opensRange,M.outside.opensRange_ι]
  let u := b ≫ (d ≫ s)
  have hfm : f ≫ j M d ≫ M.toBase = b ≫ d := by
    have hOut : M.outsideInclusion ≫ M.toBase = M.outside.ι := M.modelInclusion_toBase true
    rw [← Category.assoc f, H.w,Category.assoc c,hOut]
    exact pullback.condition
  have hfs : f ≫ π M d s = u := by
    change f ≫ j M d ≫ M.toBase ≫ s = b ≫ d ≫ s
    simpa only [Category.assoc] using congrArg (· ≫ s) hfm
  let a₀ := scalarFibreOpenImmersion b a v P (rfl : b ≫ (d ≫ s) = u)
  let W := pullback (π M d s) p
  let g₁ : W ⟶ Z M d := pullback.fst _ _
  let v₁ : W ⟶ B := pullback.snd _ _
  let P₁ : IsPullback g₁ v₁ (π M d s) p := IsPullback.of_hasPullback _ _
  let a₁ := scalarFibreOpenImmersion f g₁ v₁ P₁ hfs
  have h₀ : a₀.opensRange = i.opensRange :=
    (scalarFibreOpenImmersion_opensRange ..).trans ((congrArg (fun O => a ⁻¹ᵁ O) hb).trans hi.symm)
  let E := IsOpenImmersion.isoOfRangeEq i a₀ (by rw [← Scheme.Hom.coe_opensRange,← Scheme.Hom.coe_opensRange,h₀])
  have hE := IsOpenImmersion.isoOfRangeEq_hom_fac i a₀ (by
    rw [← Scheme.Hom.coe_opensRange,← Scheme.Hom.coe_opensRange,h₀])
  let k := E.hom ≫ a₁
  refine ⟨k,inferInstance,?_,?_,?_⟩
  · change (E.hom ≫ a₁).opensRange = _
    have hs : Function.Surjective E.hom := by
      intro x
      refine ⟨E.inv x,?_⟩
      exact congrArg (fun g : pullback u p ⟶ pullback u p => g x) E.inv_hom_id
    have hr : Set.range (E.hom ≫ a₁) = Set.range a₁ := hs.range_comp a₁
    apply TopologicalSpace.Opens.ext
    change Set.range (E.hom ≫ a₁) = _
    rw [hr,← Scheme.Hom.coe_opensRange,scalarFibreOpenImmersion_opensRange,hf]
  · change (E.hom ≫ a₁) ≫ v₁ = i ≫ v
    rw [Category.assoc,scalarFibreOpenImmersion_toScalar,← scalarFibreOpenImmersion_toScalar b a v P
      (rfl : b ≫ (d ≫ s) = u),← Category.assoc,hE]
  · change (E.hom ≫ a₁) ≫ g₁ ≫ j M d ≫ M.toBase = i ≫ a ≫ d
    have hL : a₁ ≫ g₁ ≫ j M d ≫ M.toBase = pullback.fst u p ≫ b ≫ d := by
      have hA := scalarFibreOpenImmersion_toOriginal f g₁ v₁ P₁ hfs
      rw [reassoc_of% hA,hfm]
    have hR : a₀ ≫ a ≫ d = pullback.fst u p ≫ b ≫ d :=
      (reassoc_of% (scalarFibreOpenImmersion_toOriginal b a v P (rfl : b ≫ (d ≫ s) = u))) d
    calc
      _ = E.hom ≫ (a₁ ≫ g₁ ≫ j M d ≫ M.toBase) := Category.assoc _ _ _
      _ = E.hom ≫ (a₀ ≫ a ≫ d) := congrArg (E.hom ≫ ·) (hL.trans hR.symm)
      _ = _ := by rw [← Category.assoc E.hom,hE]

#print axioms exists_scalarStrictTransform_markedOpen

end
end MumfordUpstream
