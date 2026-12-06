import MumfordUpstream.NormalChartFormCoefficients
import MumfordUpstream.HolomorphicNormalAnalyticPrimitive

/-! Local analytic exactness of the residue sequence in a complex
product chart. The two coefficient functions represent
the tangential term and the term multiplied by the logarithmic normal
covector. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev Tangential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

private abbrev Ambient (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  (E × ℂ) [⋀^Fin n]→L[ℂ] ℂ

private theorem tangentialCoefficient_add {n : ℕ} (a b : Ambient E n) :
    ambientTangentialCoefficient (a+b) =
      ambientTangentialCoefficient a + ambientTangentialCoefficient b := by
  ext v
  rfl

private theorem normalCoefficient_add {n : ℕ} (a b : Ambient E (n + 1)) :
    ambientNormalCoefficient (a+b) =
      ambientNormalCoefficient a + ambientNormalCoefficient b := by
  ext v
  rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem ambientHorizontalExtension_analyticAt {n : ℕ}
    {a : E × ℂ → Tangential E n} {z : E × ℂ} (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℂ (fun y => ambientHorizontalExtension (a y)) z :=
  (((ambientHorizontalExtensionCLM (E := E) n).analyticAt (a z)).comp ha).congr
    (Eventually.of_forall fun y => ambientHorizontalExtensionCLM_apply (a y))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem ambientVerticalExtension_analyticAt {n : ℕ}
    {a : E × ℂ → Tangential E n} {z : E × ℂ} (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℂ (fun y => ambientVerticalExtension (a y)) z :=
  (((ambientVerticalExtensionCLM (E := E) n).analyticAt (a z)).comp ha).congr
    (Eventually.of_forall fun y => ambientVerticalExtensionCLM_apply (a y))

/-- The residue is zero exactly when the logarithmic form germ is
represented by an ordinary analytic form germ. -/
theorem exists_ordinaryFormGerm_iff_zero_residue (n : ℕ) (x : E)
    (a : E × ℂ → Tangential E (n + 1)) (b : E × ℂ → Tangential E n)
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0)) :
    (∃ A : E × ℂ → Ambient E (n + 1), AnalyticAt ℂ A (x,0) ∧
      ∀ᶠ z in 𝓝 (x,(0 : ℂ)), ambientTangentialCoefficient (A z) = a z ∧
        z.2 • ambientNormalCoefficient (A z) = b z) ↔
      restrictNormalGerm x (b : Germ (𝓝 (x,(0 : ℂ))) (Tangential E n)) = 0 := by
  constructor
  · rintro ⟨A,_,hA⟩
    apply Germ.coe_eq.mpr
    have ht : Tendsto (fun y : E => (y,(0 : ℂ))) (𝓝 x) (𝓝 (x,(0 : ℂ))) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hA] with y hy
    change b (y,0) = 0
    have h : b (y,0) = (0 : ℂ) • ambientNormalCoefficient (A (y,0)) := hy.2.symm
    exact h.trans (zero_smul ℂ (ambientNormalCoefficient (A (y,0))))
  · intro h
    obtain ⟨g,hg,hgEq⟩ := exists_analytic_normalQuotient x b hb h
    let A (z : E × ℂ) := ambientHorizontalExtension (a z) + ambientVerticalExtension (g z)
    have ha' := ambientHorizontalExtension_analyticAt ha
    have hg' := ambientVerticalExtension_analyticAt hg
    refine ⟨A,ha'.add hg',?_⟩
    filter_upwards [hgEq] with z hz
    simp only [A,tangentialCoefficient_add,normalCoefficient_add,
      ambientTangentialCoefficient_horizontalExtension,ambientTangentialCoefficient_verticalExtension,
      ambientNormalCoefficient_horizontalExtension,ambientNormalCoefficient_verticalExtension,
      add_zero,zero_add,hz,and_self]

/-- Every tangential analytic form germ is the residue of an actual
logarithmic coefficient germ. The extension is constant in the normal
coordinate and multiplies the normal logarithmic covector. -/
theorem exists_analyticGerm_with_normalResidue (n : ℕ) (x : E)
    (b₀ : E → Tangential E n) (hb₀ : AnalyticAt ℂ b₀ x) :
    ∃ b : E × ℂ → Tangential E n, AnalyticAt ℂ b (x,0) ∧
      restrictNormalGerm x (b : Germ (𝓝 (x,(0 : ℂ))) (Tangential E n)) = b₀ :=
  ⟨b₀ ∘ Prod.fst,hb₀.comp analyticAt_fst,rfl⟩

#print axioms exists_ordinaryFormGerm_iff_zero_residue
#print axioms exists_analyticGerm_with_normalResidue

end
end MumfordUpstream.LogarithmicMeridian
