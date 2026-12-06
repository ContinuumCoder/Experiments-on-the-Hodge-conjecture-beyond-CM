import MumfordUpstream.PureHodgeInteriorImage

/-! The pure structure of an interior subquotient can be constructed
from stable Hodge projectors. Polarization enters when a rational
section preserving Hodge types is required. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped DirectSum TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private abbrev Piece {n : ℕ} (H : Pure V n) (i : ℕ × ℕ) := H.piece i.1 i.2

private theorem typed_projector_comm {n : ℕ} (H : Pure V n) (G : Pure W n)
    (f : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W))
    (hf : ∀ i, (Piece H i).map f ≤ Piece G i) (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) :
    f (pureProjector H i x) = pureProjector G i (f x) := by
  have ht := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp H.isInternal |>.2
  have hx : x ∈ ⨆ j, Piece H j := ht.symm ▸ Submodule.mem_top
  apply Submodule.iSup_induction (Piece H) (motive := fun y =>
    f (pureProjector H i y) = pureProjector G i (f y)) hx
  · intro j y hy
    have hz := hf j ⟨y,hy,rfl⟩
    by_cases h : j = i
    · subst j
      rw [pureProjector_apply_of_mem H i hy,pureProjector_apply_of_mem G i hz]
    · rw [pureProjector_apply_of_mem_ne H hy h,pureProjector_apply_of_mem_ne G hz h,map_zero]
  · simp only [map_zero]
  · intro u v hu hv
    simp only [map_add,hu,hv]

variable {n : ℕ} (H : Pure V n) (E : Submodule ℚ V)

private abbrev e := E.subtype.baseChange ℂ
private abbrev Q (i : ℕ × ℕ) := (Piece H i).comap (e E)

private theorem baseChangeSubtype_injective : Function.Injective (e E) := by
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  exact Module.Flat.lTensor_preserves_injective_linearMap E.subtype Subtype.val_injective

private theorem comapPieces_iSupIndep : iSupIndep (Q H E) := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp H.isInternal |>.1
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hy
  apply baseChangeSubtype_injective E
  rw [map_zero]
  apply (Submodule.disjoint_def.mp (h i)) (e E x) hx
  have hle : (⨆ j, ⨆ _ : j ≠ i, Q H E j).map (e E) ≤ ⨆ j, ⨆ _ : j ≠ i, Piece H j := by
    simp only [Submodule.map_iSup]
    exact iSup₂_mono (fun _ _ => Submodule.map_comap_le _ _)
  exact hle ⟨x,hy,rfl⟩

private theorem comapPieces_iSup_eq_top
    (hE : ∀ i x, x ∈ (e E).range → pureProjector H i x ∈ (e E).range) :
    (⨆ i, Q H E i) = ⊤ := by
  classical
  letI : DirectSum.Decomposition (Piece H) := H.isInternal.chooseDecomposition
  apply top_unique
  intro x _
  let T := ⨆ i, Q H E i
  have h (i : ℕ × ℕ) : pureProjector H i (e E x) ∈ T.map (e E) := by
    obtain ⟨y,hy⟩ := hE i (e E x) (LinearMap.mem_range_self _ _)
    refine ⟨y,Submodule.mem_iSup_of_mem i ?_,hy⟩
    rw [Submodule.mem_comap,hy]
    exact pureProjector_mem H i _
  have hx : e E x ∈ T.map (e E) := by
    rw [← DirectSum.sum_support_decompose (Piece H) (e E x)]
    exact Submodule.sum_mem _ (fun i _ => h i)
  obtain ⟨y,hy,he⟩ := hx
  exact baseChangeSubtype_injective E he ▸ hy

/-- A rational subspace stable under the Hodge projectors inherits the
intersection of each Hodge piece with its complexification. -/
def pureOfStableSubmodule
    (hE : ∀ i x, x ∈ (e E).range → pureProjector H i x ∈ (e E).range) : Pure E n where
  piece p q := Q H E (p,q)
  piece_eq_bot_of_add_ne p q hpq := by
    change (H.piece p q).comap (e E) = ⊥
    rw [H.piece_eq_bot_of_add_ne p q hpq]
    exact LinearMap.ker_eq_bot.mpr (baseChangeSubtype_injective E)
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (comapPieces_iSupIndep H E) (comapPieces_iSup_eq_top H E hE)
  conjugate_mem_iff p q x := by
    change e E (conjugate E x) ∈ H.piece p q ↔ e E x ∈ H.piece q p
    rw [baseChange_conjugate]
    exact H.conjugate_mem_iff p q (e E x)

/-- The image of a stable subspace under an ordinary restriction map
with Hodge-stable kernel inherits the induced pure structure. -/
theorem exists_pureImage_of_stableSubmodule (r : V →ₗ[ℚ] W)
    (hR : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hE : ∀ i x, x ∈ (e E).range → pureProjector H i x ∈ (e E).range) :
    ∃ G : Pure (E.map r) n, ∀ i : ℕ × ℕ,
      (G.piece i.1 i.2).map ((E.map r).subtype.baseChange ℂ) =
        (Piece H i).map (r.baseChange ℂ) ⊓ ((E.map r).subtype.baseChange ℂ).range := by
  let L := pureOfStableSubmodule H E hE
  let J := E.map r
  let f : E →ₗ[ℚ] J := (r.comp E.subtype).codRestrict J (fun x => ⟨x.val,x.property,rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,he⟩ := y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let s := J.subtype.baseChange ℂ
  have heq : s.comp (f.baseChange ℂ) = (r.baseChange ℂ).comp (e E) := by
    rw [← LinearMap.baseChange_comp,← LinearMap.baseChange_comp]
    rfl
  have hs := baseChangeSubtype_injective J
  have hL (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] E) :
      e E (pureProjector L i x) = pureProjector H i (e E x) :=
    typed_projector_comm L H (e E) (fun j => Submodule.map_comap_le _ _) i x
  have hker (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] E) (hx : f.baseChange ℂ x = 0) :
      f.baseChange ℂ (pureProjector L i x) = 0 := by
    apply hs
    rw [map_zero,← LinearMap.comp_apply,heq,LinearMap.comp_apply,hL]
    apply hR i
    rw [← LinearMap.comp_apply,← heq,LinearMap.comp_apply,hx,map_zero]
  let G := pureOfSurjectiveWithStableKernel L f hf hker
  refine ⟨G,?_⟩
  intro i
  change ((Q H E i).map (f.baseChange ℂ)).map s = (Piece H i).map (r.baseChange ℂ) ⊓ s.range
  apply le_antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨⟨e E y,hy,?_⟩,LinearMap.mem_range_self _ _⟩
    exact (DFunLike.congr_fun heq y).symm
  · rintro z ⟨⟨x,hx,hxz⟩,⟨y,hyz⟩⟩
    obtain ⟨a,ha⟩ := LinearMap.baseChange_surjective ℂ hf y
    have ha' : r.baseChange ℂ (e E a) = z := (DFunLike.congr_fun heq a).symm.trans
      (congrArg s ha |>.trans hyz)
    have hdiff : r.baseChange ℂ (x - e E a) = 0 := by rw [map_sub,hxz,ha',sub_self]
    have hp := hR i _ hdiff
    rw [map_sub,pureProjector_apply_of_mem H i hx,map_sub,hxz,sub_eq_zero] at hp
    refine ⟨f.baseChange ℂ (pureProjector L i a),⟨_,pureProjector_mem L i a,rfl⟩,?_⟩
    exact (DFunLike.congr_fun heq _).trans ((congrArg (r.baseChange ℂ) (hL i a)).trans hp.symm)

#print axioms pureOfStableSubmodule
#print axioms exists_pureImage_of_stableSubmodule

end
end MumfordUpstream.PureHodgeTransport
