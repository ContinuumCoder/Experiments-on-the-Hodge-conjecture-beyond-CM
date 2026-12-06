import MumfordUpstream.PureHodgeImage

/-! A projector-stable subspace has a pure image in a quotient of a polarized
Hodge structure by a projector-stable kernel. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped DirectSum TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private abbrev Piece {n : ℕ} (H : Pure V n) (i : ℕ × ℕ) := H.piece i.1 i.2

theorem pureProjector_commutes_of_mapsPieces {n : ℕ} (H : Pure V n)
    (T : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (hT : ∀ i, (Piece H i).map T ≤ Piece H i)
    (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) :
    T (pureProjector H i x) = pureProjector H i (T x) := by
  have htop := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp H.isInternal |>.2
  have hx : x ∈ ⨆ j, Piece H j := htop.symm ▸ Submodule.mem_top
  apply Submodule.iSup_induction (Piece H)
    (motive := fun y => T (pureProjector H i y) = pureProjector H i (T y)) hx
  · intro j y hy
    have hTy : T y ∈ Piece H j := hT j ⟨y,hy,rfl⟩
    by_cases e : j = i
    · subst j
      rw [pureProjector_apply_of_mem H i hy, pureProjector_apply_of_mem H i hTy]
    · rw [pureProjector_apply_of_mem_ne H hy e, pureProjector_apply_of_mem_ne H hTy e, map_zero]
  · simp only [map_zero]
  · intro u v hu hv
    simp only [map_add, hu, hv]

/-- A rational subspace preserved by all complex Hodge projectors has a
rational projector preserving all pieces. -/
theorem exists_hodgePreservingProjection {n : ℕ} [FiniteDimensional ℚ V]
    (H : Pure V n) (P : PurePolarization H) (E : Submodule ℚ V)
    (hE : ∀ i x, x ∈ (E.subtype.baseChange ℂ).range →
      pureProjector H i x ∈ (E.subtype.baseChange ℂ).range) :
    ∃ t : V →ₗ[ℚ] V, t.range = E ∧ ∀ i, (Piece H i).map (t.baseChange ℂ) ≤ Piece H i := by
  let q := E.mkQ
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hQ : (q.baseChange ℂ).ker = (E.subtype.baseChange ℂ).range := by
    change (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ E.mkQ).ker =
      (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ E.subtype).range
    rw [Module.Flat.ker_lTensor_eq ℂ ℂ E.mkQ, Submodule.ker_mkQ]
  have hKer (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) (hx : q.baseChange ℂ x = 0) :
      q.baseChange ℂ (pureProjector H i x) = 0 := by
    change pureProjector H i x ∈ (q.baseChange ℂ).ker
    rw [hQ]
    exact hE i x (hQ ▸ LinearMap.mem_ker.mpr hx)
  obtain ⟨s,hs,hType⟩ := exists_pureSection_of_stableKernel H q P E.mkQ_surjective hKer
  let t : V →ₗ[ℚ] V := LinearMap.id - s.comp q
  have hsq (x : V) : q (s (q x)) = q x := DFunLike.congr_fun hs (q x)
  refine ⟨t, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨u,rfl⟩
      rw [← E.ker_mkQ]
      change q (u - s (q u)) = 0
      rw [map_sub, hsq, sub_self]
    · intro hx
      have hz : q x = 0 := LinearMap.mem_ker.mp (E.ker_mkQ.symm ▸ hx)
      exact ⟨x, by change x - s (q x) = x; rw [hz,map_zero,sub_zero]⟩
  · intro i y hy
    obtain ⟨x,hx,rfl⟩ := hy
    unfold t
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    exact (Piece H i).sub_mem hx (hType i ⟨q.baseChange ℂ x,⟨x,hx,rfl⟩,rfl⟩)

/-- The pure structure on the restricted image has exact Hodge lifts in
the ambient projective source. -/
theorem exists_pureInteriorImage {p : ℕ} [FiniteDimensional ℚ V]
    (H : Pure V (2*p)) (P : PurePolarization H) (r : V →ₗ[ℚ] W) (E : Submodule ℚ V)
    (hR : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hE : ∀ i x, x ∈ (E.subtype.baseChange ℂ).range →
      pureProjector H i x ∈ (E.subtype.baseChange ℂ).range) :
    ∃ G : Pure (E.map r) (2*p),
      (∀ i, (G.piece i.1 i.2).map ((E.map r).subtype.baseChange ℂ) =
        (Piece H i).map (r.baseChange ℂ) ⊓ ((E.map r).subtype.baseChange ℂ).range) ∧
      (G.hodgeClasses p).map (E.map r).subtype ≤ (H.hodgeClasses p).map r := by
  obtain ⟨t,ht,hType⟩ := exists_hodgePreservingProjection H P E hE
  let J := E.map r
  let g : V →ₗ[ℚ] W := r.comp t
  have hg : g.range = J := by rw [LinearMap.range_comp,ht]
  let f : V →ₗ[ℚ] J := g.codRestrict J fun x => hg ▸ LinearMap.mem_range_self g x
  have hf : Function.Surjective f := by
    intro y
    have hy : y.val ∈ g.range := hg.symm ▸ y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  have hComp : J.subtype.comp f = r.comp t := rfl
  have hCompC := congrArg (LinearMap.baseChange ℂ) hComp
  simp only [LinearMap.baseChange_comp] at hCompC
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hInj : Function.Injective (J.subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap J.subtype Subtype.val_injective
  have hKer (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) (hx : f.baseChange ℂ x = 0) :
      f.baseChange ℂ (pureProjector H i x) = 0 := by
    have hy : r.baseChange ℂ (t.baseChange ℂ x) = 0 := by
      rw [← LinearMap.comp_apply, ← hCompC,LinearMap.comp_apply,hx,map_zero]
    apply hInj
    rw [map_zero, ← LinearMap.comp_apply, hCompC, LinearMap.comp_apply,
      pureProjector_commutes_of_mapsPieces H _ hType]
    exact hR i _ hy
  let G := pureOfSurjectiveWithStableKernel H f hf hKer
  refine ⟨G, ?_, ?_⟩
  · intro i
    apply le_antisymm
    · rintro z ⟨y,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨⟨t.baseChange ℂ x,hType i ⟨x,hx,rfl⟩,(DFunLike.congr_fun hCompC x).symm⟩, ?_⟩
      exact LinearMap.mem_range_self _ _
    · rintro z ⟨⟨x,hx,hxz⟩,⟨y,hyz⟩⟩
      obtain ⟨a,ha⟩ := LinearMap.baseChange_surjective ℂ hf y
      have ha' : r.baseChange ℂ (t.baseChange ℂ a) = z := by
        rw [← LinearMap.comp_apply, ← hCompC, LinearMap.comp_apply, ha, hyz]
      have hd : r.baseChange ℂ (x - t.baseChange ℂ a) = 0 := by
        rw [map_sub,hxz,ha',sub_self]
      have hp := hR i _ hd
      rw [map_sub, pureProjector_apply_of_mem H i hx,
        ← pureProjector_commutes_of_mapsPieces H _ hType, map_sub, hxz, sub_eq_zero] at hp
      refine ⟨f.baseChange ℂ (pureProjector H i a), ⟨_,pureProjector_mem H i a,rfl⟩, ?_⟩
      exact (DFunLike.congr_fun hCompC _).trans hp.symm
  · rw [← map_hodgeClasses_eq_pureQuotient H P f hf hKer, ← Submodule.map_comp, hComp]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨t x, ?_, rfl⟩
    have hx' : (1 : ℂ) ⊗ₜ[ℚ] x ∈ Piece H (p,p) := hx
    exact hType (p,p) ⟨_,hx',LinearMap.baseChange_tmul t 1 x⟩

#print axioms exists_pureInteriorImage

end
end MumfordUpstream.PureHodgeTransport
