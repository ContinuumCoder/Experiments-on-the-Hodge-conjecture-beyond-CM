import MumfordUpstream.CurveTateSurfaceBasis
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Functor
import MumfordUpstream.ProjectiveRationalConnectedness

/-! Surface classes supplied by Conte–Murre use their reduced native
supports as members of the relative Hilbert functor. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped Polynomial

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev C₀ := Foundations.Scheme.ProjectiveSpace.complexBase

/-- The degree-four statement of Conte and Murre, applied to rationally
connected smooth projective fourfolds. -/
def ConteMurreForRationallyConnectedFourfolds : Prop :=
  ∀ F : Variety, F.complexDimension = 4 → RationallyConnected F →
    F.rationalHodgeClasses 2 ≤ F.rationalAlgebraicClasses 2

/-- The finite basis may be chosen to consist of individual surfaces. -/
theorem exists_surface_basis_of_rationallyConnected_fourfold_tate_quotient
    (conteMurre : ConteMurreForRationallyConnectedFourfolds)
    (F : Variety) (hd : F.complexDimension = 4) (hR : RationallyConnected F)
    {L : Type} [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]
    (q : F.rationalCohomology 4 →ₗ[ℚ] L) (hLift : (F.rationalHodgeClasses 2).map q = ⊤) :
    ∃ (r : ℕ) (D : Fin r → DimensionCycleSupport F 2),
      LinearIndependent ℚ (fun i => q (D i).rationalCycleClass) ∧
      Submodule.span ℚ (Set.range (fun i => q (D i).rationalCycleClass)) = ⊤ :=
  exists_surface_basis_of_tate_quotient F (F.rationalHodgeClasses 2) q hLift (conteMurre F hd hR)

variable {S : Scheme} {X : Over S} (b : C₀ ⟶ S) {F : Variety}

/-- The integral closed support of each surface on the fibre is an
actual closed Hilbert family over the complex point. -/
def hilbertFamilyOfCycleSupport
    (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap)
    {k : ℕ} (D : DimensionCycleSupport F k) : Hilbert.Functor.Family X (Over.mk b) := by
  let j := D.inclusion ≫ e.hom
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (D.inclusion ≫ e.hom))
  let I := j.ker
  let g := Hilbert.Functor.familyProjection X I
  let v := j.toImage
  let : IsIso v := inferInstanceAs (IsIso j.toImage)
  have hv : v ≫ g = D.structureMap := by
    change (j.toImage ≫ I.subschemeι ≫ Hilbert.Functor.ambientProjection X (Over.mk b)) = _
    rw [← Category.assoc, show j.toImage ≫ I.subschemeι = j from j.toImage_imageι, Category.assoc,he]
    rfl
  have hg : inv v ≫ D.structureMap = g := by rw [← hv, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  let : LocallyOfFinitePresentation D.structureMap := inferInstance
  change Hilbert.Functor.Family X (Over.mk b)
  refine ⟨I, ?_, ?_, ?_⟩
  · change Flat g
    exact hg ▸ (inferInstance : Flat (inv v ≫ D.structureMap))
  · change IsProper g
    exact hg ▸ (inferInstance : IsProper (inv v ≫ D.structureMap))
  · change LocallyOfFinitePresentation g
    exact hg ▸ (inferInstance : LocallyOfFinitePresentation (inv v ≫ D.structureMap))

/-- The chosen Hilbert family cuts out the original integral support,
with the same inclusion into the actual relative fibre. -/
theorem hilbertFamilyOfCycleSupport_closedSupport
    (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap)
    {k : ℕ} (D : DimensionCycleSupport F k) :
    ∃ v : D.scheme ≅ (hilbertFamilyOfCycleSupport b e he D).val.subscheme,
      v.hom ≫ (hilbertFamilyOfCycleSupport b e he D).val.subschemeι = D.inclusion ≫ e.hom := by
  let j := D.inclusion ≫ e.hom
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (D.inclusion ≫ e.hom))
  exact ⟨asIso j.toImage, j.toImage_imageι⟩

#print axioms exists_surface_basis_of_rationallyConnected_fourfold_tate_quotient
#print axioms hilbertFamilyOfCycleSupport_closedSupport

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
