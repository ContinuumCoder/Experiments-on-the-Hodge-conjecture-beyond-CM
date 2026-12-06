import MumfordUpstream.ProjectiveBoundaryLocalization
import MumfordUpstream.CompactInteriorOrthogonality

/-! The duality step in projective boundary localization. The remaining
input is detection of a neighborhood restriction by the proper cover. -/

namespace Mumford.Coniveau

open CategoryTheory Set TopologicalSpace Mumford.Betti
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactMeaning
open MumfordUpstream.CompactInteriorOrthogonality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 3200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev unionImage {X : Variety} {k : ℕ} (E : Fin k → Variety)
    (j : ∀ i, (E i).toOver ⟶ X.toOver) : Set X.analyticSpace :=
  ⋃ i, range (pointsMap (j i))

theorem exists_pairing_separator (X : Variety) (p n : ℕ) (hX : p+n = 2*X.complexDimension)
    (G : Submodule ℚ (X.rationalCohomology p)) {a : X.rationalCohomology p} (ha : a ∉ G) :
    ∃ b : X.rationalCohomology n, pairing X p n hX a b ≠ 0 ∧
      ∀ v ∈ G, pairing X p n hX v b = 0 := by
  obtain ⟨ℓ,hℓa,hℓ⟩ := Submodule.exists_le_ker_of_notMem ha
  let PD := X.poincareDuality p n hX
  let r := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (TopCat.of X.analyticSpace) n
  let b := r.symm (ℓ.comp PD.inv.hom)
  have hPair (v : X.rationalCohomology p) : pairing X p n hX v b = ℓ v := by
    change (r b) (PD.hom v) = ℓ v
    rw [r.apply_symm_apply]
    change ℓ (PD.inv (PD.hom v)) = ℓ v
    rw [PD.hom_inv_id_apply]
  refine ⟨b, ?_, fun v hv => (hPair v).trans (hℓ hv)⟩
  rw [hPair]
  exact hℓa

theorem pullback_eq_zero_of_pairing_pushforward_eq_zero {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hX : p+n = 2*X.complexDimension) (hY : q+n = 2*Y.complexDimension)
    (a : Y.rationalCohomology n)
    (ha : ∀ v, pairing Y q n hY (pushforward f p q n hX hY v) a = 0) :
    pullback f n a = 0 := by
  let s := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (TopCat.of X.analyticSpace) n
  apply s.injective
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso (X.poincareDuality p n hX).hom).surjective z
  rw [map_zero,LinearMap.zero_apply]
  change pairing X p n hX v (pullback f n a) = 0
  rw [← pairing_pushforward f p q n hX hY v a]
  exact ha v

theorem supportedCohomology_le_divisorGysin_of_neighborhood_detection
    (X : Variety) (hX : 5+5 = 2*X.complexDimension) (k : ℕ)
    (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ X.toOver)
    (hE : ∀ i, 3+5 = 2*(E i).complexDimension)
    (hDetect : ∀ b : X.rationalCohomology 5, (∀ i, pullback (j i) 5 b = 0) →
      ∃ N : Opens X.analyticSpace, unionImage E j ⊆ N ∧
        subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) N 5 b = 0) :
    supportedCohomology X (unionImage E j) 5 ≤
      ⨆ i, (pushforward (j i) 3 5 5 (hE i) hX).range := by
  classical
  let Z := unionImage E j
  let G := ⨆ i, (pushforward (j i) 3 5 5 (hE i) hX).range
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
    ((isCompact_range (pointsMap (j i)).hom.continuous).isClosed)
  let U : Opens X.analyticSpace := ⟨Zᶜ,hZ.isOpen_compl⟩
  intro a ha
  change a ∈ G
  by_contra hf
  obtain ⟨b,hb,hPair⟩ := exists_pairing_separator X 5 5 hX G hf
  have hPull (i : Fin k) : pullback (j i) 5 b = 0 := by
    apply pullback_eq_zero_of_pairing_pushforward_eq_zero (j i) 3 5 5 (hE i) hX b
    intro v
    apply hPair
    exact (le_iSup (fun i => (pushforward (j i) 3 5 5 (hE i) hX).range) i) ⟨v,rfl⟩
  obtain ⟨N,hN,hNb⟩ := hDetect b hPull
  have hB : b ∈ (interiorExtension U 5).hom.range := by
    apply (mem_interiorExtension_range_iff_exists_neighborhood_zero U 5 b).mpr
    refine ⟨N, ?_,hNb⟩
    change Zᶜᶜ ⊆ (N : Set X.analyticSpace)
    rw [compl_compl]
    exact hN
  have hOpen : Functor.singularCohomologyPullback Q (Opens.inclusion' (X := TopCat.of X.analyticSpace) U) 5 a = 0 := by
    rw [supportedCohomology_eq_ker,LinearMap.mem_ker] at ha
    exact ha
  have hOrtho := (restrict_eq_zero_iff_orthogonal_interior X.complexDimension U 5 5 hX a).mp hOpen b hB
  have hBA : pairing X 5 5 hX b a = 0 := by
    simpa only [compactPairing,pairing,LinearMap.comp_apply,LinearMap.dualMap_apply,
      X.poincareDuality_apply,complexManifoldOrdinaryCap_apply] using hOrtho
  have hAB : pairing X 5 5 hX a b = 0 := by
    rw [pairing_middle_graded_comm X 5 hX a b,hBA,smul_zero]
  exact hb hAB

#print axioms supportedCohomology_le_divisorGysin_of_neighborhood_detection
#print axioms exists_pairing_separator
#print axioms pullback_eq_zero_of_pairing_pushforward_eq_zero

end
end Mumford.Coniveau
