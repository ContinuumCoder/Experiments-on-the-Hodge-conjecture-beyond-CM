import MumfordUpstream.InvariantPrincipalizationProgram
import OAI.AlgebraicGeometry.Resolution.Blowups.ControlledIdealProtectedOpen
import OAI.AlgebraicGeometry.Resolution.Blowups.ControlledIdealKernel
import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.Projectivity

/-! Projective geometry and the exact reduced boundary of a control-one program. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Resolution.Blowups
open Smooth.ControlPrefix.Construction GlobalBlowup.Data.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev complexBase := OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation

def controlPrefix_endpointProjectivePresentation {b : ℕ} {X Y : Scheme}
    {f : X ⟶ complexBase} {g : Y ⟶ complexBase} {J : X.IdealSheafData} {K : Y.IdealSheafData}
    (P : SmoothControlPrefix b X f J Y g K) (A : Presentation X f) : Presentation Y g := by
  induction P with
  | stop => exact A
  | @blowup X hX hN f J I hI hb hp hs hbl Y g K tail ih =>
      exact ih (GlobalBlowup.Projectivity.Construction.globalBlowupProjectivePresentation A I hI)

theorem controlPrefix_preserves_unit_open {X Y : Scheme}
    {f : X ⟶ complexBase} {g : Y ⟶ complexBase} {J : X.IdealSheafData} {K : Y.IdealSheafData}
    (P : SmoothControlPrefix 1 X f J Y g K) (O : X.Opens) (hO : J.comap O.ι = ⊤) :
    IsIso (P.toBase ∣_ O) := by
  induction P with
  | stop => exact inferInstanceAs (IsIso (𝟙 _ ∣_ O))
  | @blowup X hX hN f J I hI hb hp hs hbl Y g K tail ih =>
      let π := globalBlowupToBase I hI
      have hIopen : I.comap O.ι = ⊤ := by
        have hJI : J ≤ I := by simpa only [pow_one] using hp
        have hm := Scheme.IdealSheafData.comap_mono O.ι hJI
        change J.comap O.ι ≤ I.comap O.ι at hm
        rw [hO] at hm
        exact top_unique hm
      let : IsIso (π ∣_ O) :=
        ControlledIdealProtectedOpen.Construction.globalBlowup_isIso_on_open_of_comap_top I hI O hIopen
      have hJopen : (GlobalControlled.Ideal.Construction.globalBlowupControlledIdeal I J hI 1).comap
          (π ⁻¹ᵁ O).ι = ⊤ := by
        rw [ControlledIdealProtectedOpen.Construction.globalBlowupControlledIdeal_restrict_of_comap_top
          I J hI 1 O hIopen,hO,Scheme.IdealSheafData.comap_top]
      let : IsIso (tail.toBase ∣_ π ⁻¹ᵁ O) := ih _ hJopen
      change IsIso ((tail.toBase ≫ π) ∣_ O)
      exact (morphismRestrict_comp tail.toBase π O).symm ▸
        (inferInstance : IsIso ((tail.toBase ∣_ π ⁻¹ᵁ O) ≫ (π ∣_ O)))

private theorem mem_support_mul {X : Scheme} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  rw [Scheme.IdealSheafData.support_mul]
  change x ∈ ((I.support ⊔ J.support : TopologicalSpace.Closeds X) : Set X) ↔ _
  rw [TopologicalSpace.Closeds.coe_sup]
  rfl

private theorem mem_support_comap {X Y : Scheme} (I : X.IdealSheafData) (q : Y ⟶ X) (x : Y) :
    x ∈ (I.comap q).support ↔ q x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

/-- In a control-one program the support of the total transform is the
union of the transformed controlled ideal and all boundary components.
This description follows the actual canonical boundary ideals. -/
theorem controlOne_totalSupport_iff {X Y : Scheme}
    {f : X ⟶ complexBase} {g : Y ⟶ complexBase} {J : X.IdealSheafData} {K : Y.IdealSheafData}
    (P : SmoothControlPrefix 1 X f J Y g K) {β : Type} (D : β → X.IdealSheafData) (x : Y) :
    (P.toBase x ∈ J.support ∨ ∃ i, P.toBase x ∈ (D i).support) ↔
      (x ∈ K.support ∨ ∃ i, x ∈ (P.endpointBoundary D i).support) := by
  induction P generalizing β with
  | stop => exact Iff.rfl
  | @blowup X hX hN f J I hI hb hp hs hbl Y g K tail ih =>
      let π := globalBlowupToBase I hI
      let E := I.comap π
      let J' := GlobalControlled.Ideal.Construction.globalBlowupControlledIdeal I J hI 1
      let D' := CanonicalBoundaryTransform.Construction.globalBlowupCanonicalBoundary I hI D
      let y := tail.toBase x
      change (π y ∈ J.support ∨ ∃ i, π y ∈ (D i).support) ↔
        (x ∈ K.support ∨ ∃ i, x ∈ (tail.endpointBoundary D' i).support)
      rw [← ih D']
      have hJ : J.comap π = E * J' := by
        have h := GlobalControlled.Factorization.Construction.globalBlowup_controlledIdeal_factorization I J hI 1 hp
        simpa only [pow_one] using h.symm
      have hDj (i : β) : E * D' (some i) ≤ (D i).comap π := by
        simpa only [pow_one, E, D', CanonicalBoundaryTransform.Construction.globalBlowupCanonicalBoundary,
          GlobalControlled.Ideal.Construction.globalBlowupControlledIdeal] using
          ControlledIdealKernel.Construction.controlledIdealSheaf_exceptional_mul_le I (D i) 1 π
      have hDk (i : β) : (D i).comap π ≤ D' (some i) :=
        GlobalControlled.Ideal.Construction.totalIdeal_le_controlledIdealSheaf I (D i) 1 π
      have hMain : π y ∈ J.support ↔ y ∈ E.support ∨ y ∈ J'.support := by
        rw [← mem_support_comap J π, hJ, mem_support_mul]
      constructor
      · rintro (h | ⟨i,hi⟩)
        · rcases hMain.mp h with he | hj
          · exact Or.inr ⟨none,he⟩
          · exact Or.inl hj
        · have he := Scheme.IdealSheafData.support_antitone (hDj i) ((mem_support_comap _ _ _).mpr hi)
          rcases (mem_support_mul E (D' (some i)) y).mp he with he | hi
          · exact Or.inr ⟨none,he⟩
          · exact Or.inr ⟨some i,hi⟩
      · rintro (h | ⟨i,hi⟩)
        · exact Or.inl (hMain.mpr (Or.inr h))
        · cases i with
          | none => exact Or.inl (hMain.mpr (Or.inl hi))
          | some i => exact Or.inr ⟨i, (mem_support_comap _ _ _).mp
              (Scheme.IdealSheafData.support_antitone (hDk i) hi)⟩

/-- Equivariant principalization of an invariant ideal on a smooth
projective scheme, with the actual étale coordinate atlas of the reduced
boundary and an isomorphism on the complementary open. -/
theorem exists_projective_invariant_principalization {X : Scheme} [IsIntegral X]
    (f : X ⟶ complexBase) [Smooth f] (A : Presentation X f)
    (J : X.IdealSheafData) (hJ : J ≠ ⊥) (s : X ⟶ X) [Etale s]
    (hs : s ≫ s = 𝟙 X) (hOver : s ≫ f = f) (hInv : J.comap s = J) :
    ∃ (Y : Scheme) (g : Y ⟶ complexBase) (π : Y ⟶ X) (r : Y ⟶ Y)
      (β : Type) (_ : Fintype β) (D : β → Y.IdealSheafData),
      IsIntegral Y ∧ Smooth g ∧ Nonempty (Presentation Y g) ∧ IsProper π ∧ π ≫ f = g ∧
      r ≫ π = π ≫ s ∧ r ≫ r = 𝟙 Y ∧ IsIso (π ∣_ J.support.compl) ∧
      Nonempty (Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas g D [Finset.univ]) ∧
      (∀ x : Y, π x ∈ J.support ↔ ∃ i, x ∈ (D i).support) := by
  let : AlgebraicGeometry.IsNoetherian X := A.isNoetherian
  obtain ⟨Y,g,K,P,r,hK,hB,_,hπ,hSq⟩ :=
    exists_invariant_principalization_program f J hJ s hs hOver hInv
  let D : Fin 0 → X.IdealSheafData := fun i => i.elim0
  let O : X.Opens := J.support.compl
  have hO : J.comap O.ι = ⊤ :=
    ControlledIdealKernel.Construction.idealSheaf_comap_eq_top_of_avoids_support J O.ι (fun x => x.2)
  refine ⟨Y,g,P.toBase,r,P.endpointLabels (Fin 0),inferInstance,P.endpointBoundary D,
    P.endpoint_integral,P.endpoint_smooth,⟨controlPrefix_endpointProjectivePresentation P A⟩,
    inferInstance,P.over,hπ,hSq,controlPrefix_preserves_unit_open P _ hO,
    P.endpointBoundary_atlas D hB,?_⟩
  intro x
  have h := controlOne_totalSupport_iff P D x
  have hEmpty₀ : ¬ ∃ i, P.toBase x ∈ (D i).support := fun ⟨i,_⟩ => i.elim0
  have hEmpty₁ : x ∉ K.support := by rw [hK, Scheme.IdealSheafData.support_top]; exact fun e => e
  simpa only [hEmpty₀,hEmpty₁,or_false,false_or] using h

#print axioms controlPrefix_endpointProjectivePresentation
#print axioms controlPrefix_preserves_unit_open
#print axioms controlOne_totalSupport_iff
#print axioms exists_projective_invariant_principalization

end
end MumfordUpstream
