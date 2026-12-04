import Mathlib.MeasureTheory.Integral.TorusIntegral

/-! Separate any one coordinate of the actual cube integral into a
one-dimensional interval integral. -/

namespace MumfordUpstream.CubicAnalyticJets

open MeasureTheory Metric Set

noncomputable section

/-- The same positive unit box as in the manifold's cube integration. -/
def unitBox (n : ℕ) : Set (Fin n → ℝ) := Icc 0 (fun _ => 1)

/-- Fubini in any coordinate of the standard box, in the normalized
interval convention used by the angular parametrizations. -/
theorem unitBoxIntegral_iterate {n : ℕ} (f : (Fin (n+1) → ℝ) → ℂ)
    (hf : IntegrableOn f (unitBox (n+1))) (i : Fin (n+1)) :
    (∫ x in unitBox (n+1), f x) =
      ∫ t in (0 : ℝ)..1, ∫ x in unitBox n, f (i.insertNth t x) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hBox : e ⁻¹' unitBox (n+1) = Icc 0 1 ×ˢ unitBox n :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← he.map_eq, setIntegral_map_equiv, hBox, Measure.volume_eq_prod, setIntegral_prod,
    intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  · rfl
  · rwa [← he.integrableOn_comp_preimage e.measurableEmbedding, hBox] at hf

/-- The same separation with the chosen coordinate integrated first,
while the remaining coordinates are held fixed. -/
theorem unitBoxIntegral_iterateLast {n : ℕ} (f : (Fin (n+1) → ℝ) → ℂ)
    (hf : IntegrableOn f (unitBox (n+1))) (i : Fin (n+1)) :
    (∫ x in unitBox (n+1), f x) =
      ∫ x in unitBox n, ∫ t in (0 : ℝ)..1, f (i.insertNth t x) := by
  rw [unitBoxIntegral_iterate f hf i]
  apply intervalIntegral_integral_swap
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hBox : e ⁻¹' unitBox (n+1) = Icc 0 1 ×ˢ unitBox n :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hInt : IntegrableOn (f ∘ e) (Icc 0 1 ×ˢ unitBox n) := by
    rwa [← he.integrableOn_comp_preimage e.measurableEmbedding, hBox] at hf
  rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hInt

private theorem continuous_boxCoordinateInsertion {n : ℕ} (i : Fin (n+1)) (a : ℝ) :
    Continuous (fun x : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) a x) := by
  apply continuous_pi
  intro j
  induction j using Fin.succAboveCases i with
  | x => simpa only [Fin.insertNth_apply_same] using continuous_const
  | p j => simpa only [Fin.insertNth_apply_succAbove] using continuous_apply j

private theorem continuous_integrableOn_unitBox {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : Continuous f) : IntegrableOn f (unitBox n) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

private theorem unitBoxIntegral_one (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x in unitBox 1, f x) = ∫ t in (0 : ℝ)..1, f ![t] := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hBox : (e ⁻¹' unitBox 1) = Icc 0 1 :=
    (OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc _ _
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  calc
    _ = ∫ t in e ⁻¹' unitBox 1, f (e t) :=
      (he.setIntegral_preimage_emb e.measurableEmbedding f (unitBox 1)).symm
    _ = _ := by
      rw [hBox, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      apply congrArg f
      funext j
      fin_cases j
      rfl

/-- The four nonradial parameters are integrated with latitude outermost,
followed by the two transverse circles and the sphere's longitude. -/
theorem unitBoxIntegral_nestedLatitudes (f : (Fin 4 → ℝ) → ℂ) (hf : Continuous f) :
    (∫ x in unitBox 4, f x) =
      ∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1,
        f ![t,v,h,l] := by
  rw [unitBoxIntegral_iterate f (continuous_integrableOn_unitBox hf) (2 : Fin 4)]
  apply intervalIntegral.integral_congr
  intro h _
  dsimp only
  let F (x : Fin 3 → ℝ) := f ((2 : Fin 4).insertNth h x)
  have hF : Continuous F := hf.comp (continuous_boxCoordinateInsertion _ _)
  change (∫ x in unitBox 3, F x) = _
  rw [unitBoxIntegral_iterate F (continuous_integrableOn_unitBox hF) 0]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  let G (x : Fin 2 → ℝ) := F ((0 : Fin 3).insertNth t x)
  have hG : Continuous G := hF.comp (continuous_boxCoordinateInsertion _ _)
  change (∫ x in unitBox 2, G x) = _
  rw [unitBoxIntegral_iterate G (continuous_integrableOn_unitBox hG) 0]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [unitBoxIntegral_one]
  apply intervalIntegral.integral_congr
  intro l _
  apply congrArg f
  funext j
  fin_cases j <;> rfl

/-- Fubini for the full tube in the latitude, axis, equation,
longitude, radial integration order. -/
theorem unitBoxIntegral_nestedSphereRadial (f : (Fin 5 → ℝ) → ℂ) (hf : Continuous f) :
    (∫ x in unitBox 5, f x) =
      ∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        f ![s,t,v,h,l] := by
  let i : Fin 5 := 0
  let G (x : Fin 4 → ℝ) := ∫ s in (0 : ℝ)..1, f (i.insertNth s x)
  have hI : Continuous (fun p : (Fin 4 → ℝ) × ℝ => i.insertNth (α := fun _ => ℝ) p.2 p.1) := by
    apply continuous_pi
    intro j
    induction j using Fin.succAboveCases i with
    | x => simpa only [Fin.insertNth_apply_same] using continuous_snd
    | p j =>
      simp_rw [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp continuous_fst
  have hG : Continuous G := by
    have hEq : G = fun x => ∫ s in Icc (0 : ℝ) 1, f (i.insertNth s x) := by
      funext x
      rw [show G x = ∫ s in (0 : ℝ)..1, f (i.insertNth s x) from rfl,
        intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hEq]
    exact continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun x s => f (i.insertNth s x)) (hf.comp hI)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  rw [unitBoxIntegral_iterateLast f (continuous_integrableOn_unitBox hf) i]
  change (∫ x in unitBox 4, G x) = _
  rw [unitBoxIntegral_nestedLatitudes G hG]
  apply intervalIntegral.integral_congr
  intro h _
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro v _
  apply intervalIntegral.integral_congr
  intro l _
  change (∫ s in (0 : ℝ)..1, f (i.insertNth s ![t,v,h,l])) =
    ∫ s in (0 : ℝ)..1, f ![s,t,v,h,l]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg f
  funext j
  fin_cases j <;> rfl

#print axioms unitBoxIntegral_iterate
#print axioms unitBoxIntegral_iterateLast
#print axioms unitBoxIntegral_nestedLatitudes
#print axioms unitBoxIntegral_nestedSphereRadial

end
end MumfordUpstream.CubicAnalyticJets
