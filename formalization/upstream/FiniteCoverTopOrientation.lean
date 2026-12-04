import MumfordUpstream.FiniteCoverOpenCompactTrace
import MumfordUpstream.FiniteCoverSheetExcision
import MumfordUpstream.ConnectedCompactTopTrace
import OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTraceDimension

/-! # Normalization of the compact top covering trace by complex orientation -/

namespace MumfordUpstream.FiniteCoverTopOrientation

open CategoryTheory TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open MumfordUpstream.FiniteCoverOpenCompactTrace MumfordUpstream.FiniteCoverSheetExcision
open MumfordUpstream.ConnectedCompactTopTrace MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTrace
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (d : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [SecondCountableTopology M] [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 N] [PathConnectedSpace M]
  {p : TopCat.of M ⟶ TopCat.of N} (P : FiniteCover p)

private abbrev W (V : Opens N) := (Opens.map p).obj V

/-- A complex sheet over one nonempty connected open fixes the scale of
the finite-cover trace on the whole connected manifold. The map on
compactly supported cochains is the actual sum over singular lifts. -/
theorem compactTrace_preserves_top (V : Opens N) (U : Opens (W (p := p) V))
    [PathConnectedSpace U] (e : V ≃ₜ U)
    (he : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e)
    (hei : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e.symm)
    (hco : ((TopCat.isoOfHomeo e).hom ≫ U.inclusion') ≫ inverseImageOpenMap p V = 𝟙 _)
    (hcl : IsClosed (U : Set (W (p := p) V))) :
    HomologicalComplex.homologyMap (compactTrace P) (2 * d) ≫ complexManifoldTrace d (M := N) =
      complexManifoldTrace d (M := M) := by
  let A := W (p := p) V
  let u := compactSupportOpenExtension (X := TopCat.of A) U (2 * d)
  let v := compactSupportOpenExtension (X := TopCat.of M) A (2 * d)
  let w := compactSupportOpenExtension (X := TopCat.of N) V (2 * d)
  let P' := restrictCover P V
  let t := HomologicalComplex.homologyMap (compactTrace P) (2 * d)
  let t' := HomologicalComplex.homologyMap (compactTrace P') (2 * d)
  let E := TopCat.isoOfHomeo (X := TopCat.of V) (Y := TopCat.of U) e
  let a := ProperCompactSupportPullback.compactSupportedCohomologyProperPullback Q E.hom e.isProperMap (2 * d)
  have h₁ : v ≫ t = t' ≫ w := trace_openExtension P V (2 * d)
  have h₂ : u ≫ t' = a := compactTrace_extension_sheet P' U E e.isProperMap hco hcl (2 * d)
  have ht : (u ≫ v) ≫ complexManifoldTrace d (M := M) = complexManifoldTrace d (M := U) := by
    rw [Category.assoc]
    exact (congrArg (u ≫ ·) (complexManifoldTrace_open d A)).trans (complexManifoldTrace_open d U)
  let : IsIso (complexManifoldTrace d (M := M)) := topTrace_isIso d
  let : IsIso (complexManifoldTrace d (M := U)) := topTrace_isIso d
  let : Epi (u ≫ v) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro c
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (complexManifoldTrace d (M := U))).surjective
      (complexManifoldTrace d (M := M) c)
    exact ⟨z, (ConcreteCategory.bijective_of_isIso (complexManifoldTrace d (M := M))).injective
      ((ConcreteCategory.congr_hom ht z).trans hz)⟩
  apply (cancel_epi (u ≫ v)).mp
  change (u ≫ v) ≫ t ≫ complexManifoldTrace d (M := N) =
    (u ≫ v) ≫ complexManifoldTrace d (M := M)
  rw [ht, Category.assoc u, ← Category.assoc v, h₁,
    Category.assoc t', complexManifoldTrace_open d V, ← Category.assoc u, h₂]
  exact ComplexManifoldTraceDimension.complexManifoldTrace_homeomorph d e he hei

#print axioms compactTrace_preserves_top

end

end MumfordUpstream.FiniteCoverTopOrientation
