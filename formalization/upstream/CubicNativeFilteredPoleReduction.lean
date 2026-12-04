import MumfordUpstream.CubicActualPointPoleMaps
import MumfordUpstream.CubicAnalyticSimplePoleHypercohomology
import MumfordUpstream.CubicHodgeReduction

/-! # The filtered comparison required for the compact cubic calculation -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).isRightAdjoint
local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _

abbrev WitnessRelativeBetti6 :=
  relativeSingularCohomology (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 6

abbrev WitnessPoleHypercohomology5 := (ambientHypercohomology 5).obj ambientPoleComplex

/-- The two-term pole complex recovers the actual global constrained form.
The form is represented by its holomorphic restriction to the complement
and its local numerators on the original compact ambient. -/
def witnessPoleHypercohomologyForm : WitnessPoleHypercohomology5 ≃ₗ[ℂ] WitnessGlobalDoublePoleForms :=
  ambientPoleHypercohomologyIso_of_simplePole_vanishing.symm.toLinearEquiv.trans
    (globalPoleSectionsIso 5 2 singularSupport).toLinearEquiv

/-- Ordinary relative Betti class of a represented global double-pole form. -/
def witnessGlobalDoublePoleClass : WitnessGlobalDoublePoleForms →ₗ[ℂ] WitnessRelativeBetti6 :=
  ambientGlobalDoublePoleToRelativeBetti.hom.comp (globalPoleSectionsIso 5 2 singularSupport).inv.hom

theorem witnessGlobalDoublePoleClass_of_hypercohomology (a : WitnessPoleHypercohomology5) :
    witnessGlobalDoublePoleClass (witnessPoleHypercohomologyForm a) = ambientPoleToRelativeBetti a := by
  let g := globalPoleSectionsIso 5 2 singularSupport
  let e := ambientPoleHypercohomologyIso_of_simplePole_vanishing
  change ambientGlobalDoublePoleToRelativeBetti (g.inv (g.hom (e.inv a))) = ambientPoleToRelativeBetti a
  rw [Iso.hom_inv_id_apply, ambientGlobalDoublePoleToRelativeBetti_viaPoleHypercohomology]
  change ambientPoleToRelativeBetti (e.hom (e.inv a)) = ambientPoleToRelativeBetti a
  rw [Iso.inv_hom_id_apply]

/-- The two point maps and the covering sign in the filtered localization
calculation, expressed on the native representative of a pole class. -/
def witnessOddPointConditions (a : WitnessPoleHypercohomology5) : Prop :=
  let form := witnessPoleHypercohomologyForm a
  globalPoleSign 5 2 singularSupport singularSupport_sign form = -form ∧
    doublePoleJet chartEquation0_ne_zero (actualGlobalFirstPointPole form) = 0 ∧
    doublePoleJet chartEquation1_ne_zero (actualGlobalSecondPointPole form) = 0

theorem witnessPoleHypercohomology_eq_zero_of_odd_point_conditions (a : WitnessPoleHypercohomology5)
    (h : witnessOddPointConditions a) : a = 0 := by
  obtain ⟨hOdd, h₀, h₁⟩ := h
  exact witnessPoleHypercohomologyForm.injective
    ((actualOddPoleForm_eq_zero_of_local_jet_maps _ hOdd h₀ h₁).trans witnessPoleHypercohomologyForm.map_zero.symm)

/-- Under filtered de Rham and localization comparison, the odd (F^4)
intersection classes lift through the actual relative Betti map and obey
the two local point conditions. Such a subspace is zero. -/
theorem witnessRelativeBetti_eq_bot_of_filtered_pole_comparison (V : Submodule ℂ WitnessRelativeBetti6)
    (filteredComparison : ∀ x ∈ V, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = x ∧ witnessOddPointConditions a) : V = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, ha, hp⟩ := filteredComparison x hx
  change x = 0
  obtain ⟨hOdd, h₀, h₁⟩ := hp
  have h : witnessPoleHypercohomologyForm a = 0 := actualOddPoleForm_eq_zero_of_local_jet_maps _ hOdd h₀ h₁
  rw [← ha, ← witnessGlobalDoublePoleClass_of_hypercohomology, h, map_zero]

/-- The original (F^3 IH^4) vanishing follows from the comparison of its
Tate twist with relative degree-six Betti classes. The hypothesis uses the
actual map from the analytic pole complex and the normalized point maps. -/
theorem compactWitnessOddFiltration_eq_bot_of_native_comparison
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (toRelative : ComplexWitnessIH4 →ₗ[ℂ] WitnessRelativeBetti6) (hinj : Function.Injective toRelative)
    (filteredComparison : ∀ x ∈ F 3 ⊓ compactWitnessOddIH4, ∃ a : WitnessPoleHypercohomology5,
      ambientPoleToRelativeBetti a = toRelative x ∧ witnessOddPointConditions a) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  have hbot : (F 3 ⊓ compactWitnessOddIH4).map toRelative = ⊥ := by
    apply witnessRelativeBetti_eq_bot_of_filtered_pole_comparison
    rintro _ ⟨x, hx, rfl⟩
    exact filteredComparison x hx
  apply le_antisymm _ bot_le
  intro x hx
  have h : toRelative x ∈ (F 3 ⊓ compactWitnessOddIH4).map toRelative := ⟨x, hx, rfl⟩
  change x = 0
  exact hinj (((Submodule.mem_bot ℂ).mp (hbot ▸ h)).trans toRelative.map_zero.symm)

#print axioms witnessPoleHypercohomologyForm
#print axioms witnessGlobalDoublePoleClass_of_hypercohomology
#print axioms witnessRelativeBetti_eq_bot_of_filtered_pole_comparison
#print axioms compactWitnessOddFiltration_eq_bot_of_native_comparison

end

end MumfordUpstream.CubicAmbientTopology
