import OAI.AlgebraicGeometry.Resolution.Blowups.Finite.UniformControlPrograms
import OAI.AlgebraicGeometry.Resolution.Blowups.ControlPrefix.ComparisonCoherence
import OAI.AlgebraicGeometry.Resolution.Blowups.ControlPrefix.Boundary
import OAI.AlgebraicGeometry.Resolution.Blowups.EmptyBoundaryAtlas
import OAI.AlgebraicGeometry.Resolution.Blowups.Uniform.IncidenceControlPrefix

/-! Equivariant control-one programs from the dimension-uniform resolution algorithm. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Resolution.Blowups
open Smooth.ControlPrefix.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev complexBase := OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

/-- A control program's comparison over an involution is itself an
involution, by coherence of the comparison morphisms. -/
theorem controlPrefix_selfComparison_sq {b : ℕ} {X Y : Scheme} {f : X ⟶ complexBase}
    {g : Y ⟶ complexBase} {J : X.IdealSheafData} {K : Y.IdealSheafData}
    (P : SmoothControlPrefix b X f J Y g K) (s : X ⟶ X) (r : Y ⟶ Y)
    (hs : s ≫ s = 𝟙 _) (h : P.EtaleComparison P s r) : r ≫ r = 𝟙 _ := by
  have hc := SmoothControlPrefix.EtaleComparison.comp P P s r h P s r h
  rw [hs] at hc
  exact SmoothControlPrefix.EtaleComparison.endpoint_unique P P _ _ _ hc
    (SmoothControlPrefix.EtaleComparison.refl P)

/-- The terminating control-one program on a smooth integral projective
scheme with invariant ideal carries the involution on its actual
endpoint. The comparison respects every blowup in the program. -/
theorem exists_invariant_principalization_program {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] (f : X ⟶ complexBase) [Smooth f]
    (J : X.IdealSheafData) (hJ : J ≠ ⊥) (s : X ⟶ X) [Etale s]
    (hs : s ≫ s = 𝟙 X) (hOver : s ≫ f = f) (hInv : J.comap s = J) :
    ∃ (Y : Scheme) (g : Y ⟶ complexBase) (K : Y.IdealSheafData)
      (P : SmoothControlPrefix 1 X f J Y g K) (r : Y ⟶ Y),
      K = ⊤ ∧ P.boundaryCompatible (Fin 0) (fun i => i.elim0) ∧
      P.EtaleComparison P s r ∧ r ≫ P.toBase = P.toBase ≫ s ∧ r ≫ r = 𝟙 _ := by
  let D (_ : Unit) (i : Fin 0) : X.IdealSheafData := i.elim0
  let E (a : Unit) : Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas f (D a) [Finset.univ] :=
    Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas.empty f
  obtain ⟨d, schedule, hprogram⟩ := Finite.UniformControlPrograms.Construction.exists_finite_uniform_control_programs
    1 (by decide) (fun _ : Unit => X) (fun _ => f) (fun _ => J) (fun _ => hJ) D E
  let C := Finite.DimensionControlProgramSystems.Construction.finiteDimensionControlProgramSystem d
  obtain ⟨Y, g, K, P, hP⟩ := hprogram ()
  have hK : K = ⊤ := by
    have ht := C.terminal (by decide : 0 < 1) hP
    simpa only [Nat.sub_self, Smooth.DifferentialIdealSheaf.Construction.smoothDifferentialIdealSheaf_zero] using ht
  obtain ⟨r, hr⟩ := C.comparison hP hP s hOver hInv (fun i => Fin.elim0 i)
  have hTrace := C.hasTrace hP
  have hB := SmoothControlPrefix.uniformBoundaryCompatible.boundaryCompatible P (D ())
    (hTrace.uniformBoundaryCompatible P (D ()) (C.incidenceTrace schedule))
  have hOver' := (SmoothControlPrefix.EtaleComparison.endpoint_pullback P P s r hr).2.1.w
  exact ⟨Y,g,K,P,r,hK,hB,hr,hOver',controlPrefix_selfComparison_sq P s r hs hr⟩

#print axioms controlPrefix_selfComparison_sq
#print axioms exists_invariant_principalization_program

end
end MumfordUpstream
