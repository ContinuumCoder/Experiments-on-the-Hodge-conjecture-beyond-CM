import MumfordUpstream.GenericMultisection

/-! The finite étale opens of the relative Hilbert multisections can be
shrunk simultaneously to one principal open in the original coordinate. -/

namespace Mumford.GenericMultisection

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev A := Spec (.of ℂ[X])

private def openRestrictionIso {X Y : Scheme} (f : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V) :
    Arrow.mk (f ∣_ V ∣_ (V.ι ⁻¹ᵁ U)) ≅ Arrow.mk (f ∣_ U) :=
  morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U) ≪≫ morphismRestrictEq f (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr h])

private theorem restrictFiniteEtaleSurjective_le {X Y : Scheme} (f : X ⟶ Y) {U V : Y.Opens}
    (h : U ≤ V) (hf : IsFinite (f ∣_ V)) (he : Etale (f ∣_ V))
    (hs : Function.Surjective (f ∣_ V)) :
    IsFinite (f ∣_ U) ∧ Etale (f ∣_ U) ∧ Function.Surjective (f ∣_ U) := by
  let r := V.ι ⁻¹ᵁ U
  let e := openRestrictionIso f h
  have hPB := (isPullback_morphismRestrict (f ∣_ V) r).flip
  refine ⟨(MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) e).mp
    (MorphismProperty.of_isPullback (P := @IsFinite) hPB hf),
    (MorphismProperty.arrow_mk_iso_iff (P := @Etale) e).mp
    (MorphismProperty.of_isPullback (P := @Etale) hPB he),?_⟩
  intro x
  obtain ⟨y,hy⟩ := hs ⟨x.val,h x.property⟩
  have hxy : f y.val = x.val := by
    have h₀ := congrArg Subtype.val hy
    exact (morphismRestrict_base_coe f V y).symm.trans h₀
  have hyU : f y.val ∈ U := hxy.symm ▸ x.property
  refine ⟨⟨y.val,hyU⟩,?_⟩
  apply Subtype.ext
  exact (morphismRestrict_base_coe f U _).trans hxy

/-- A finite collection of actual Hilbert multisections remains finite
étale surjective on a common principal affine parameter open. Any
previously excluded finite parameters stay excluded. -/
theorem exists_commonFiniteEtalePrincipalOpen {I : Type} [Finite I]
    (X : I → Scheme) (p : ∀ i, X i ⟶ A) (V : I → A.Opens)
    (hη : ∀ i, genericPoint A ∈ V i)
    (hf : ∀ i, IsFinite (p i ∣_ V i))
    (he : ∀ i, Etale (p i ∣_ V i))
    (hs : ∀ i, Function.Surjective (p i ∣_ V i))
    (g₀ : ℂ[X]) (hg₀ : g₀ ≠ 0) :
    ∃ g : ℂ[X], g ≠ 0 ∧ g₀ ∣ g ∧
      ∀ i, let U : A.Opens := PrimeSpectrum.basicOpen g
        U ≤ V i ∧ IsFinite (p i ∣_ U) ∧ Etale (p i ∣_ U) ∧ Function.Surjective (p i ∣_ U) := by
  let B : A.Opens := ⟨⋂ i, (V i : Set A), isOpen_iInter_of_finite fun i => (V i).2⟩
  have hB : genericPoint A ∈ B := Set.mem_iInter.mpr hη
  let b : Set (PrimeSpectrum ℂ[X]) := (B : Set A)
  have hOpen : IsOpen b := B.2
  obtain ⟨_,⟨_,⟨d,rfl⟩,rfl⟩,hd,hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show genericPoint A ∈ b from hB) hOpen
  have hd₀ : d ≠ 0 := by rintro rfl; simp at hd
  let g := d*g₀
  refine ⟨g,mul_ne_zero hd₀ hg₀,⟨d,mul_comm _ _⟩,fun i => ?_⟩
  have hU : (PrimeSpectrum.basicOpen g : A.Opens) ≤ V i := by
    intro x hx
    exact Set.mem_iInter.mp (hsub ((PrimeSpectrum.basicOpen_mul_le_left d g₀) hx)) i
  exact ⟨hU,restrictFiniteEtaleSurjective_le (p i) hU (hf i) (he i) (hs i)⟩

#print axioms exists_commonFiniteEtalePrincipalOpen

end
end Mumford.GenericMultisection
