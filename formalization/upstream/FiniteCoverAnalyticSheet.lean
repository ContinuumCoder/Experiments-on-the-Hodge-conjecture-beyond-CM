import MumfordUpstream.FiniteCoverBettiGysin
import OAI.AlgebraicGeometry.Cycles.Functoriality.LocalOrientation

/-! # A complex sheet from the analytic local diffeomorphism property -/

namespace MumfordUpstream.FiniteCoverAnalyticSheet

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.FiniteCoverBettiGysin MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.Cycles.Functoriality.LocalOrientation.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportDualCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (d : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N] [LocallyPathConnectedSpace N]
  [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 N] [PathConnectedSpace M]
  {p : TopCat.of M ⟶ TopCat.of N} (P : FiniteCover p) (hp : IsProperMap p)

private abbrev H (Z : Type) [TopologicalSpace Z] (s : ℕ) := Basic.singularCohomology Q (TopCat.of Z) s
private abbrev Hc (Z : Type) [TopologicalSpace Z] (r : ℕ) := compactSupportedCohomology Q (TopCat.of Z) r
private abbrev W (V : Opens N) := (Opens.map p).obj V

set_option linter.unusedSectionVars false in
private theorem exists_sheet
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω p) :
    ∃ (V : Opens N) (U : Opens (W (p := p) V)) (e : V ≃ₜ U),
      IsPathConnected (U : Set (W (p := p) V)) ∧
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e ∧
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e.symm ∧
      ((TopCat.isoOfHomeo e).hom ≫ U.inclusion') ≫ inverseImageOpenMap p V = 𝟙 _ ∧
      IsClosed (U : Set (W (p := p) V)) := by
  let x : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨φ, hx, hφ⟩ := hl x
  let t := analyticPartialSourceTarget φ
  have hy : p x ∈ φ.target := (hφ hx).symm ▸ φ.map_source hx
  let V : Opens N := ⟨pathComponentIn φ.target (p x), φ.open_target.pathComponentIn _⟩
  have hV : IsPathConnected (V : Set N) := isPathConnected_pathComponentIn hy
  let I : V → analyticPartialTarget φ := Opens.inclusion pathComponentIn_subset
  let s : V → analyticPartialSource φ := t.symm ∘ I
  have hs (v : V) : p (s v).val = v.val := by
    rw [hφ (s v).property]
    exact congrArg Subtype.val (t.apply_symm_apply (I v))
  let sW : V → W (p := p) V := fun v => ⟨(s v).val, show p (s v).val ∈ V from (hs v).symm ▸ v.property⟩
  let U : Opens (W (p := p) V) := ⟨Subtype.val ⁻¹' φ.source, φ.open_source.preimage continuous_subtype_val⟩
  let f := inverseImageOpenMap p V
  let eF : V → U := fun v => ⟨sW v, (s v).property⟩
  let eG : U → V := fun z => f z.val
  have hF (v : V) : eG (eF v) = v := Subtype.ext (hs v)
  have hG (z : U) : eF (eG z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    apply φ.toPartialEquiv.injOn
    · exact (s (eG z)).property
    · exact z.property
    · rw [← hφ (s (eG z)).property, ← hφ z.property, hs]
      rfl
  have hS : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ s := by
    apply (ContMDiff.subtypeVal_comp_iff (analyticPartialSource φ) s).mp
    intro v
    change ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (fun u : V => φ.invFun u.val) v
    apply contMDiffAt_subtype_iff.mpr
    exact (φ.contMDiffOn_invFun.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).contMDiffAt
      (φ.open_target.mem_nhds ((I v).property))
  have hW : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ sW :=
    (ContMDiff.subtypeVal_comp_iff (W (p := p) V) sW).mp
      ((contMDiff_subtype_val (U := analyticPartialSource φ)).comp hS)
  have hEF : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ eF :=
    (ContMDiff.subtypeVal_comp_iff U eF).mp hW
  have hEG : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ eG := by
    apply (ContMDiff.subtypeVal_comp_iff V eG).mp
    exact (hl.contMDiff.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)
  let e : V ≃ₜ U := ⟨⟨eF, eG, hF, hG⟩, hEF.continuous, hEG.continuous⟩
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hV
  let : PathConnectedSpace U := e.surjective.pathConnectedSpace e.continuous
  refine ⟨V, U, e, isPathConnected_iff_pathConnectedSpace.mpr inferInstance,
    hEF.of_le (by simp), hEG.of_le (by simp), ?_, ?_⟩
  · ext v
    exact congrArg Subtype.val (hF v)
  · have hset : (U : Set (W (p := p) V)) = {z | sW (f z) = z} := by
      ext z
      constructor
      · intro hz
        exact congrArg Subtype.val (hG ⟨z, hz⟩)
      · intro hz
        change z.val ∈ φ.source
        rw [← congrArg Subtype.val hz]
        exact (s (f z)).property
    rw [hset]
    exact isClosed_eq (hW.continuous.comp f.hom.continuous) continuous_id

/-- The local analytic diffeomorphism property supplies the complex sheet
used to identify cochain trace with the canonical Gysin map. -/
theorem coverTrace_eval_of_isLocalDiffeomorph
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω p)
    (r s : ℕ) (hn : s + r = 2*d) (a : H M s) (b : Hc N r) :
    compactSupportEvaluation d (M := N) s r hn (HomologicalComplex.homologyMap (trace P) s a) b =
      compactSupportEvaluation d (M := M) s r hn a (compactSupportedCohomologyProperPullback Q p hp r b) := by
  obtain ⟨V, U, e, hpath, hf, hi, hc, hcl⟩ := exists_sheet d hl
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hpath
  exact coverTrace_eval d P hp V U e hf hi hc hcl r s hn a b

#print axioms coverTrace_eval_of_isLocalDiffeomorph

end

end MumfordUpstream.FiniteCoverAnalyticSheet
