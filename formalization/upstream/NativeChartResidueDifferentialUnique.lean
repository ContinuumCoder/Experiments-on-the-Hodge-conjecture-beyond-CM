import MumfordUpstream.NativeClosedLogChartCoefficients
import MumfordUpstream.NativeChartLogFractionDifferential

/-! The signed residue uses the numerator of the supplied exterior
derivative itself, by uniqueness on the dense punctured chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (q : ℕ) := F [⋀^Fin q]→L[ℂ] ℂ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
private theorem analyticChartHolomorphicForm_eqOn (V : Opens (E × ℂ)) (q : ℕ)
    {a b : E × ℂ → Form (E × ℂ) q} (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V)
    (h : analyticChartHolomorphicForm V q a ha = analyticChartHolomorphicForm V q b hb) :
    Set.EqOn a b V := by
  let N (z : E × ℂ) := -b z
  have hN : AnalyticOnNhd ℂ N V := fun z hz => (hb z hz).neg
  have hA : AnalyticOnNhd ℂ (a+N) V := fun z hz => (ha z hz).add (hN z hz)
  have hz : analyticChartHolomorphicForm V q (a+N) hA = 0 := by
    rw [analyticChartHolomorphicForm_add V q ha hN]
    change analyticChartHolomorphicForm V q a ha +
      analyticChartHolomorphicForm V q (fun z => -b z) _ = 0
    rw [analyticChartHolomorphicForm_neg V q b hb,h,add_neg_cancel]
  exact fun z hz' => sub_eq_zero.mp
    ((analyticChartHolomorphicForm_eq_zero_iff V q (a+N) hA).mp hz z hz')

/-- Analytic extension across the hypersurface makes the regular
numerator unique. -/
theorem holomorphicChartFraction_numerator_eqOn (V : Opens (E × ℂ)) (q : ℕ)
    {a b : E × ℂ → Form (E × ℂ) q} (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V)
    (h : holomorphicChartFraction V q a ha = holomorphicChartFraction V q b hb) :
    Set.EqOn a b V := by
  let Q := normalChartPuncturedOpen V
  let a₀ (z : E × ℂ) := z.2⁻¹ • a z
  let b₀ (z : E × ℂ) := z.2⁻¹ • b z
  have ha₀ : AnalyticOnNhd ℂ a₀ Q := fun z hz => (analyticAt_snd.inv hz.2).smul (ha z hz.1)
  have hb₀ : AnalyticOnNhd ℂ b₀ Q := fun z hz => (analyticAt_snd.inv hz.2).smul (hb z hz.1)
  have h₀ : Set.EqOn a₀ b₀ Q := analyticChartHolomorphicForm_eqOn Q q ha₀ hb₀ h
  let Z : Set V := {z | a z.val = b z.val}
  have hZ : IsClosed Z := isClosed_eq ha.continuousOn.domRestrict hb.continuousOn.domRestrict
  have hS : Set.range (Opens.inclusion (show Q ≤ V from fun _ h => h.1)) ⊆ Z := by
    rintro _ ⟨z,rfl⟩
    have he := congrArg (z.val.2 • ·) (h₀ z.property)
    change z.val.2 • (z.val.2⁻¹ • a z.val) = z.val.2 • (z.val.2⁻¹ • b z.val) at he
    simp only [smul_smul,mul_inv_cancel₀ z.property.2,one_smul] at he
    exact he
  intro z hz
  exact closure_minimal hS hZ (puncturedChartRestriction_dense V ⟨z,hz⟩)

theorem nativeChartLogFraction_signed_residue_of_differential (V : Opens (E × ℂ)) (n : ℕ)
    (a : E × ℂ → Form (E × ℂ) (n+1)) (ha : AnalyticOnNhd ℂ a V)
    (b : E × ℂ → Form (E × ℂ) (n+2)) (hb : AnalyticOnNhd ℂ b V)
    (hK : nativeNormalZeroRestriction V (n+1) (analyticChartHolomorphicForm V (n+1) a ha) = 0)
    (h : Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+1)
      (holomorphicChartFraction V (n+1) a ha) = holomorphicChartFraction V (n+2) b hb) :
    analyticHolomorphicNormalResidue V (n+1) b hb =
      -Holomorphic.DeRhamComplex.differential E (normalZeroOpen V) n
        (analyticHolomorphicNormalResidue V n a ha) := by
  obtain ⟨c,hc,_,hDiff,hRes⟩ := nativeChartLogFraction_signed_residue V n a ha hK
  have he := holomorphicChartFraction_numerator_eqOn V (n+2) hb hc (h.symm.trans hDiff)
  have hw : analyticHolomorphicNormalResidue V (n+1) b hb =
      analyticHolomorphicNormalResidue V (n+1) c hc := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    exact congrArg ambientNormalCoefficient (he hz)
  exact hw.trans hRes

/-- A degree-zero logarithmic numerator represents a regular function,
so the exterior derivative has zero residue. -/
theorem nativeChartLogFraction_residue_differential_degreeZero (V : Opens (E × ℂ))
    (a : E × ℂ → Form (E × ℂ) 0) (ha : AnalyticOnNhd ℂ a V)
    (b : E × ℂ → Form (E × ℂ) 1) (hb : AnalyticOnNhd ℂ b V)
    (hK : nativeNormalZeroRestriction V 0 (analyticChartHolomorphicForm V 0 a ha) = 0)
    (h : Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) 0
      (holomorphicChartFraction V 0 a ha) = holomorphicChartFraction V 1 b hb) :
    analyticHolomorphicNormalResidue V 0 b hb = 0 := by
  have hA : ∀ x : E, (x,0) ∈ V → a (x,0) = 0 := by
    intro x hx
    have h₀ := (nativeNormalZeroRestriction_eq_zero_iff V 0 a ha).mp hK x hx
    ext v
    have hv : (⇑(ContinuousLinearMap.inl ℂ E ℂ)) ∘ (Fin.elim0 : Fin 0 → E) = v :=
      funext (fun i => i.elim0)
    exact hv ▸ DFunLike.congr_fun h₀ (Fin.elim0 : Fin 0 → E)
  let Q := chartNormalQuotient a
  obtain ⟨hQ,hAQ⟩ := analyticOnNhd_chartNormalQuotient V a ha hA
  let c (z : E × ℂ) := z.2 • extDeriv Q z
  have hc : AnalyticOnNhd ℂ c V := fun z hz => analyticAt_snd.smul (analyticAt_extDeriv (hQ z hz))
  let P := normalChartPuncturedOpen V
  have hF : holomorphicChartFraction V 0 a ha =
      analyticChartHolomorphicForm P 0 Q (fun z hz => hQ z hz.1) := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    change z.2⁻¹ • a z = Q z
    rw [hAQ z hz.1,smul_smul,inv_mul_cancel₀ hz.2,one_smul]
  have hDiff : Holomorphic.DeRhamComplex.differential (E × ℂ) P 0
      (holomorphicChartFraction V 0 a ha) = holomorphicChartFraction V 1 c hc := by
    rw [hF,analyticChartHolomorphicForm_d]
    apply analyticChartHolomorphicForm_congr
    intro z hz
    change extDeriv Q z = z.2⁻¹ • (z.2 • extDeriv Q z)
    rw [smul_smul,inv_mul_cancel₀ hz.2,one_smul]
  have he := holomorphicChartFraction_numerator_eqOn V 1 hb hc (h.symm.trans hDiff)
  apply (analyticChartHolomorphicForm_eq_zero_iff _ _ _ _).mpr
  intro z hz
  have hz' : (z,0) ∈ V := hz
  change ambientNormalCoefficient (b (z,0)) = 0
  have hzero : c (z,0) = 0 := zero_smul ℂ _
  rw [he hz',hzero]
  rfl

#print axioms nativeChartLogFraction_residue_differential_degreeZero
#print axioms holomorphicChartFraction_numerator_eqOn
#print axioms nativeChartLogFraction_signed_residue_of_differential

end
end MumfordUpstream.LogarithmicMeridian
