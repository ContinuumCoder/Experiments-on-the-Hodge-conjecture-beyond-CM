import MumfordUpstream.InvariantPrincipalizationProgram
import OAI.AlgebraicGeometry.Resolution.Blowups.ProtectedPatternProgramExistence
import OAI.AlgebraicGeometry.Resolution.Blowups.Coordinate.ChartProgramComparison
import OAI.AlgebraicGeometry.Resolution.Blowups.Finite.UniformControlPrograms
import OAI.AlgebraicGeometry.Resolution.Blowups.EmptyBoundaryAtlas

/-! # Coordinate Comparison Programs -/

namespace MumfordUpstream

noncomputable section

/-! A finite coordinate atlas shares actual common programs with one terminating global control-one program. -/

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Finite

theorem exists_comparable_control_one_with_coordinate_comparisons
    {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) [Smooth f] (J : X.IdealSheafData) (hJ : J ≠ ⊥)
    {ι : Type} [Fintype ι] (x : ι → X) (C : ∀ i, Global.CoordinateSubspaceChart.Construction.GlobalCoordinateSubspaceChart f J (x i)) :
    ∃ (Y : Scheme) (g : Y ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) (K : Y.IdealSheafData)
      (P : OAI.AlgebraicGeometry.Resolution.Blowups.Smooth.ControlPrefix.Construction.SmoothControlPrefix 1 X f J Y g K), K = ⊤ ∧
      (∀ i, Nonempty (Coordinate.ChartProgramComparison.Construction.CoordinateChartProgramComparison P (C i))) ∧
      ∀ (s : X ⟶ X) [Etale s], s ≫ f = f → J.comap s = J →
        ∃ r : Y ⟶ Y, P.EtaleComparison P s r := by
  classical
  let κ := Unit ⊕ (ι ⊕ ι)
  let F : κ → Scheme
    | .inl _ => X
    | .inr (.inl i) => (C i).modelScheme
    | .inr (.inr i) => Spec (C i).ring
  let v : ∀ a, F a ⟶ Foundations.Scheme.ProjectiveSpace.complexBase
    | .inl _ => f
    | .inr (.inl i) => (C i).modelStructure
    | .inr (.inr i) => (C i).map ≫ f
  let I : ∀ a, (F a).IdealSheafData
    | .inl _ => J
    | .inr (.inl i) => (C i).modelIdeal
    | .inr (.inr i) => J.comap (C i).map
  let : ∀ i, IsNoetherianRing (C i).ring := fun i => Algebra.FiniteType.isNoetherianRing ℂ (C i).ring
  let : ∀ a, IsIntegral (F a) := by
    intro a
    rcases a with _ | (i | i) <;> dsimp only [F] <;> infer_instance
  let : ∀ a, IsLocallyNoetherian (F a) := by
    intro a
    rcases a with _ | (i | i) <;> dsimp only [F] <;> infer_instance
  let : ∀ a, CompactSpace (F a) := by
    intro a
    rcases a with _ | (i | i) <;> dsimp only [F] <;> infer_instance
  let : ∀ a, Smooth (v a) := by
    intro a
    rcases a with _ | (i | i) <;> dsimp only [v] <;> infer_instance
  have hI (a : κ) : I a ≠ ⊥ := by
    rcases a with _ | (i | i)
    · exact hJ
    · exact (C i).modelIdeal_ne_bot
    · exact (C i).chartIdeal_ne_bot
  let D (a : κ) (_ : Fin 0) : (F a).IdealSheafData := ⊤
  let E (a : κ) : Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas (v a) (D a) [Finset.univ] := by
    convert Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas.empty (v a) using 1
  obtain ⟨d, schedule, hprogram⟩ := UniformControlPrograms.Construction.exists_finite_uniform_control_programs 1 (by decide) F v I hI D E
  let 𝒮 := DimensionControlProgramSystems.Construction.finiteDimensionControlProgramSystem d
  obtain ⟨Y, g, K, P, HP⟩ := hprogram (.inl ())
  have hterminal : K = ⊤ := by
    have ht := 𝒮.terminal (by decide : 0 < 1) HP
    simpa only [Nat.sub_self, OAI.AlgebraicGeometry.Resolution.Blowups.Smooth.DifferentialIdealSheaf.Construction.smoothDifferentialIdealSheaf_zero] using ht
  refine ⟨Y, g, K, P, hterminal, ?_, ?_⟩
  swap
  · intro s _ hOver hInv
    exact 𝒮.comparison HP HP s hOver hInv (fun i => Fin.elim0 i)
  intro i
  obtain ⟨W, w, L, Q, HQ⟩ := hprogram (.inr (.inl i))
  obtain ⟨V, z, M, R, HR⟩ := hprogram (.inr (.inr i))
  have hsym := 𝒮.etaleSymmetric_of_unit_boundary HQ
  have hpattern : Q.UnitUntilWhole := hsym.unitUntilWhole_of_coordinate_model Q
    (𝟙 (C i).modelScheme) (Category.id_comp _) (Scheme.IdealSheafData.comap_id _)
  obtain ⟨r, hr⟩ := 𝒮.comparison HP HR (C i).map rfl rfl (fun _ => Scheme.IdealSheafData.comap_top _)
  obtain ⟨s, hs⟩ := 𝒮.comparison HQ HR (C i).modelMap (C i).modelMap_ground
    (C i).modelMap_ideal (fun _ => Scheme.IdealSheafData.comap_top _)
  exact ⟨⟨W, w, L, Q, hpattern, V, z, M, R, r, hr, s, hs⟩⟩

/-- A single protected control program admits comparison with itself over
every symmetry of the ambient scheme and ideal. -/
theorem exists_comparable_control_one_with_protected_patterns
    {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) [Smooth f] (J : X.IdealSheafData) (hJ : J ≠ ⊥)
    (O : X.Opens) [Nonempty O] [CompactSpace O]
    [Smooth ((J.comap O.ι).subschemeι ≫ (O.ι ≫ f))] :
    ∃ (Y : Scheme) (g : Y ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) (K : Y.IdealSheafData)
      (P : OAI.AlgebraicGeometry.Resolution.Blowups.Smooth.ControlPrefix.Construction.SmoothControlPrefix
        1 X f J Y g K), K = ⊤ ∧
      Nonempty (ProtectedPatternChart.Construction.ProtectedPatternProgramCover P O) ∧
      ∀ (s : X ⟶ X) [Etale s], s ≫ f = f → J.comap s = J →
        ∃ r : Y ⟶ Y, P.EtaleComparison P s r := by
  obtain ⟨ι, hι, x, C, hx, hO, hcover⟩ :=
    ProtectedCoordinateSubspaceCover.Construction.exists_finite_protected_coordinate_subspace_cover f J hJ O
  let : Fintype ι := hι
  obtain ⟨Y, g, K, P, ht, hprogram, hcomparison⟩ :=
    exists_comparable_control_one_with_coordinate_comparisons f J hJ x C
  let A (i : ι) := (Classical.choice (hprogram i)).toProtectedChart O (hx i) (hO i)
  exact ⟨Y, g, K, P, ht, ⟨{ indices := ι, chart := A, cover := hcover }⟩, hcomparison⟩

#print axioms exists_comparable_control_one_with_protected_patterns

end

end MumfordUpstream
