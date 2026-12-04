import MumfordUpstream.CurveHilbertBasisFundamentalCycle
import MumfordUpstream.ProjectiveSchemeCycleComparison

/-! The ordinary cycle class of a literal Hilbert fibre on its smooth
projective fourfold. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open MumfordUpstream.CurveFlatFamilyFundamentalCycle MumfordUpstream.ProjectiveSchemeCycleComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev C := ProjectiveSpace.complexBase

variable {S : Scheme} {X : Over S} (b : C ⟶ S) {F : Variety}
  (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))

private abbrev fibreIdeal (Z : Hilbert.Functor.Family X (Over.mk b)) : F.carrier.IdealSheafData :=
  Z.val.comap e.hom

private instance fibreIdeal_noetherian (Z : Hilbert.Functor.Family X (Over.mk b)) :
    IsNoetherian (fibreIdeal b e Z).subscheme := by
  let i := (fibreIdeal b e Z).subschemeι
  let : IsNoetherian F.carrier := F.presentation.projective.isNoetherian
  let : CompactSpace (fibreIdeal b e Z).subscheme := QuasiCompact.compactSpace_of_compactSpace i
  let : IsLocallyNoetherian (fibreIdeal b e Z).subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  exact ⟨⟩

private theorem fibreDim (hF : F.complexDimension = 4) :
    2 + 2 = TranscendenceDimension.schemeTranscendenceDimension F.structureMap :=
  hF.symm.trans F.complexDimension_eq_transcendenceDimension

/-- The degree-four Betti class of the dimension-two fundamental cycle
on the actual Hilbert fibre, with its generic scheme multiplicities. -/
def hilbertFibreSurfaceClass (hF : F.complexDimension = 4)
    (Z : Hilbert.Functor.Family X (Over.mk b)) : F.rationalCohomology 4 := by
  let : IsNoetherian F.carrier := F.presentation.projective.isNoetherian
  exact GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.toOver 2 2 (fibreDim hF)
    (subschemeCycle F.toOver (fibreIdeal b e Z) 2)

/-- Pulling back the universal family to the classifying point of a
reduced integral surface gives exactly its original multiplicity-one
Betti class. -/
theorem hilbertFibreSurfaceClass_ofCycleSupport
    (hF : F.complexDimension = 4)
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap)
    (D : DimensionCycleSupport F 2) :
    hilbertFibreSurfaceClass b e hF (hilbertFamilyOfCycleSupport b e he D) =
      F.rationalCycleClass 2 (Finsupp.single D 1) := by
  let Z := hilbertFamilyOfCycleSupport b e he D
  let I := fibreIdeal b e Z
  obtain ⟨a,ha⟩ := hilbertFamilyOfCycleSupport_closedSupport b e he D
  let v := Z.val.comapIso e.hom ≪≫ asIso (pullback.snd e.hom Z.val.subschemeι)
  have hv : v.hom ≫ Z.val.subschemeι = I.subschemeι ≫ e.hom := by
    change ((Z.val.comapIso e.hom).hom ≫ pullback.snd e.hom Z.val.subschemeι) ≫ Z.val.subschemeι = _
    rw [Category.assoc,← pullback.condition,Z.val.comapIso_hom_fst_assoc]
  let i := a ≪≫ v.symm
  have hi : i.hom ≫ I.subschemeι = D.inclusion := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,← hv]
    change a.hom ≫ v.inv ≫ v.hom ≫ Z.val.subschemeι = _
    rw [v.inv_hom_id_assoc,ha]
  have hn := subschemeCycle_eq_surfaceBasisCycle D I i hi (fibreDim hF)
  let : IsNoetherian F.carrier := F.presentation.projective.isNoetherian
  change GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.toOver 2 2 (fibreDim hF)
    (subschemeCycle F.toOver I 2) = _
  rw [hn]
  exact DFunLike.congr_fun (projectiveSurfaceCycleClass_eq_scheme F 2 (fibreDim hF)) _

#print axioms hilbertFibreSurfaceClass_ofCycleSupport

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
