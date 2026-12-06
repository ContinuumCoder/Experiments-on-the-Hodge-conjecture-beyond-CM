import MumfordUpstream.FourfoldBoundaryHodgeKernel
import MumfordUpstream.AlgebraicSupportOfProjectiveImage
import MumfordUpstream.RationalConnectivityBettiDiagonalProof
import MumfordUpstream.ProjectiveBoundaryLocalizationProof

/-! The extreme middle Hodge types vanish on rationally connected
fourfolds by the Betti supported diagonal and the shift of Gysin type. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory Set Topology TopologicalSpace
open Mumford.Betti MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H₄ (X : Variety) := projectiveBettiPure X 4 (by decide)

private theorem projector_zero_of_typedMap_avoids {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {n m : ℕ} (H : Pure V n) (G : Pure W m) (f : V →ₗ[ℚ] W)
    (τ : ℕ × ℕ → ℕ × ℕ) (hType : ∀ j, (H.piece j.1 j.2).map (f.baseChange ℂ) ≤ (G.piece (τ j).1 (τ j).2))
    (i : ℕ × ℕ) (hAvoid : ∀ j, τ j ≠ i) (x : ℂ ⊗[ℚ] V) :
    pureProjector G i (f.baseChange ℂ x) = 0 := by
  let P (j : ℕ × ℕ) := H.piece j.1 j.2
  have hTop := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top P).mp H.isInternal |>.2
  have hx : x ∈ ⨆ j, P j := hTop.symm ▸ Submodule.mem_top
  apply Submodule.iSup_induction P
    (motive := fun y => pureProjector G i (f.baseChange ℂ y) = 0) hx
  · intro j y hy
    exact pureProjector_apply_of_mem_ne G (hType j ⟨y,hy,rfl⟩) (hAvoid j)
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add,hy,hz,add_zero]

/-- A boundary class is annihilated by both projectors with a zero
index in weight four. -/
theorem fourfold_openRestriction_extremeProjector_zero
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (X : Variety) (hX : X.complexDimension = 4) {U : Over ProjectiveSpace.complexBase}
    (j : U ⟶ X.toOver) [Nonempty U.left] [IsOpenImmersion j.left]
    (i : ℕ × ℕ) (hi : i.1 = 0 ∨ i.2 = 0)
    (x : X.rationalCohomology 4) (hx : (schemeBettiMap Q 4 j).hom x = 0) :
    pureProjector (H₄ X) i ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 := by
  obtain ⟨k,E,g,hE,hKer⟩ := fourfold_openRestriction_kernel_eq_threefold_Gysin j localization hX
  let g₂ (a : Fin k) := pushforward (g a) 2 4 4 (by rw [hE a]) (by rw [hX])
  have hMem : x ∈ ⨆ a, (g₂ a).range := hKer ▸ LinearMap.mem_ker.mpr hx
  apply Submodule.iSup_induction (fun a => (g₂ a).range)
    (motive := fun v => pureProjector (H₄ X) i ((1 : ℂ) ⊗ₜ[ℚ] v) = 0) hMem
  · rintro a _ ⟨v,rfl⟩
    rw [← LinearMap.baseChange_tmul (g₂ a)]
    refine projector_zero_of_typedMap_avoids (projectiveBettiPure (E a) 2 (by decide)) (H₄ X) (g₂ a)
      (fun b => (b.1+1,b.2+1)) (fun b => degreeTwo_threefold_Gysin_maps_projectiveBettiPure_piece
        (g a) (hE a) hX b.1 b.2) i ?_ _
    intro b he
    rcases hi with hi₁ | hi₂
    · exact Nat.succ_ne_zero b.1 ((congrArg Prod.fst he).trans hi₁)
    · exact Nat.succ_ne_zero b.2 ((congrArg Prod.snd he).trans hi₂)
  · rw [TensorProduct.tmul_zero,map_zero]
  · intro y z hy hz
    rw [TensorProduct.tmul_add,map_add,hy,hz,add_zero]

private theorem codimensionOneSupport_excludes_generic (X : Variety) (D : Support X 1) :
    genericPoint X.carrier ∉ D.schemePoints := by
  let : IsIntegral X.carrier := X.property
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  let Z := (D.component i).val
  have hg : genericPoint X.carrier ∈ (Z : Set X.carrier) := by
    change genericPoint X.carrier ∈ range (reducedSupportι Z) at hi
    rwa [range_reducedSupportι] at hi
  have hSub : (Set.univ : Set X.carrier) ⊆ Z := by
    rw [← genericPoint_spec X.carrier]
    exact closure_minimal (singleton_subset_iff.mpr hg) Z.isClosed
  have hFull : Z = OAI.AlgebraicGeometry.Cycles.Functoriality.Support.Construction.fullIrreducibleSupport X :=
    SetLike.coe_injective (Set.Subset.antisymm (subset_univ _) hSub)
  have hZero := OAI.AlgebraicGeometry.Cycles.Functoriality.Support.Construction.fullIrreducibleSupport_codimension X
  have he : dimensionCodimension X Z = D.codimension i := (D.component i).property
  rw [hFull,hZero] at he
  have hGe := D.codimension_ge i
  omega

private theorem supportedExtremeProjector_zero
    (localization : ProjectiveBoundaryLocalizationDegreeFive) (X : Variety) (hX : X.complexDimension = 4)
    (D : Support X 1) (i : ℕ × ℕ) (hi : i.1 = 0 ∨ i.2 = 0)
    (x : X.rationalCohomology 4) (hx : x ∈ supportedCohomology X D.points 4) :
    pureProjector (H₄ X) i ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 := by
  let O : X.carrier.Opens := ⟨D.schemePointsᶜ,D.isClosed_schemePoints.isOpen_compl⟩
  let U : Over ProjectiveSpace.complexBase := Over.mk (O.ι ≫ X.structureMap)
  let j : U ⟶ X.toOver := Over.homMk O.ι rfl
  let : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  let : Nonempty U.left := ⟨⟨genericPoint X.carrier,codimensionOneSupport_excludes_generic X D⟩⟩
  have hRange : range (schemeComplexPoints.map j) ⊆ D.pointsᶜ := by
    intro y hy hD
    have hUnderlying := D.underlying_mem_schemePoints y hD
    rw [schemeComplexPoints.range_map_of_isOpenImmersion] at hy
    obtain ⟨p,hp⟩ := hy
    have hOut : j.left p ∉ D.schemePoints := p.property
    exact hOut (hp.symm ▸ hUnderlying)
  apply fourfold_openRestriction_extremeProjector_zero localization X hX j i hi x
  let X₀ := schemeComplexPointsFunctor.obj X.toOver
  let T := schemeComplexPointsFunctor.obj U
  let m := schemeComplexPointsFunctor.map j
  let C : Set X₀ := D.pointsᶜ
  let b := subspaceInclusion X₀ C
  let a : T ⟶ TopCat.of C :=
    TopCat.ofHom ⟨fun y => ⟨m y,hRange (mem_range_self y)⟩,m.hom.continuous.subtype_mk _⟩
  have he : a ≫ b = m := by ext y; rfl
  rw [supportedCohomology_eq_ker,LinearMap.mem_ker] at hx
  change Functor.singularCohomologyPullback Q b 4 x = 0 at hx
  change Functor.singularCohomologyPullback Q m 4 x = 0
  rw [← he,Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply,hx,map_zero]

/-- Both outer degree-four Hodge types vanish on a rationally connected
fourfold by the actual supported diagonal. -/
theorem rationallyConnected_fourfold_extremeHodgePiece_eq_bot
    (X : Variety) (hX : X.complexDimension = 4) (hRC : RationallyConnected X)
    (i : ℕ × ℕ) (hi : i.1 = 0 ∨ i.2 = 0) : (H₄ X).piece i.1 i.2 = ⊥ := by
  have hTop := rationalConnectivityConiveau_of_bettiDiagonal rationalConnectivityBettiDiagonal X hRC 4 (by decide)
  have hRat (x : X.rationalCohomology 4) : pureProjector (H₄ X) i ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 := by
    have hx : x ∈ ⨆ D : Support X 1, supportedCohomology X D.points 4 := by
      change x ∈ geometricConiveau X 1 4
      rw [hTop]
      exact Submodule.mem_top
    apply Submodule.iSup_induction (fun D : Support X 1 => supportedCohomology X D.points 4)
      (motive := fun v => pureProjector (H₄ X) i ((1 : ℂ) ⊗ₜ[ℚ] v) = 0) hx
    · intro D y hy
      exact supportedExtremeProjector_zero projectiveBoundaryLocalizationDegreeFive_proved X hX D i hi y hy
    · rw [TensorProduct.tmul_zero,map_zero]
    · intro y z hy hz
      rw [TensorProduct.tmul_add,map_add,hy,hz,add_zero]
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  rw [← pureProjector_apply_of_mem (H₄ X) i hx]
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [show c ⊗ₜ[ℚ] y = c • ((1 : ℂ) ⊗ₜ[ℚ] y) by simp [TensorProduct.smul_tmul'],
      map_smul,hRat,smul_zero]
  | add y z hy hz => rw [map_add,hy,hz,add_zero]

#print axioms fourfold_openRestriction_extremeProjector_zero
#print axioms rationallyConnected_fourfold_extremeHodgePiece_eq_bot

end
end Mumford.Coniveau
