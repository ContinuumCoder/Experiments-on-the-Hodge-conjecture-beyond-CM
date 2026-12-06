import MumfordUpstream.BettiPushforwardComposition
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProjectiveAdapter
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationAmpleBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.AmpleLineBundles
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ChernEmbeddingIndependence
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ChernTensorAdditivity
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AmpleChernPositive
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Algebraicity
import OAI.AlgebraicGeometry.DivisorClass.Chern.ThomGeometricCycle

/-! An involution-invariant ample divisor class on the actual smooth
projective variety. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProjectiveAdapter.ProjectiveCoefficients
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def nativeAmpleProjectivePresentation (X : Variety) :
    HilbertConstruction.Projective.ProjectivePresentations.ProjectivePresentation X.toOver := by
  let P := X.presentation.projective
  let e := complexProjectiveIso P.ambientDimension
  let j := P.embedding ≫ e.inv
  let : IsClosedImmersion P.embedding := P.closedImmersion
  have hOver : j ≫ (projectiveSpaceOver Foundations.Scheme.ProjectiveSpace.complexBase P.ambientDimension).hom =
      X.toOver.hom := by
    change (P.embedding ≫ e.inv) ≫ _ = X.structureMap
    rw [Category.assoc, ← complexProjectiveIso_base, e.inv_hom_id_assoc]
    exact P.over_base
  exact ⟨P.ambientDimension, Over.homMk j hOver, inferInstanceAs (IsClosedImmersion j)⟩

theorem ampleLineBundleChernClass_algebraic (X : Variety)
    (L : HilbertConstruction.Line.Bundles.LineBundle X.carrier) (hL : L.IsAmple) :
    lineBundleChernClass X.presentation L ∈ X.rationalAlgebraicClasses 1 := by
  obtain ⟨α, hα, hPure, _, _⟩ := AmpleChernPositive.ampleChern_positive_representative X L hL
  have hH : X.IsRationalHodgeClass 1 (lineBundleChernClass X.presentation L) :=
    (X.isRationalHodgeClass_iff 1 _).mpr ⟨α,
      (OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp
        hPure, hα⟩
  obtain ⟨z, hz⟩ := HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional X _ hH
  refine ⟨z, ?_⟩
  rw [OAI.AlgebraicGeometry.DivisorClass.Chern.ThomGeometricCycle.rationalCycleClassMap_eq_geometric]
  exact hz

theorem exists_invariantAmpleChernClass (X : Variety) (d : X.toOver ⟶ X.toOver)
    (hSq : d ≫ d = 𝟙 _) :
    ∃ L : HilbertConstruction.Line.Bundles.LineBundle X.carrier, L.IsAmple ∧
      pullback d 2 (lineBundleChernClass X.presentation L) = lineBundleChernClass X.presentation L ∧
      lineBundleChernClass X.presentation L ∈ X.rationalAlgebraicClasses 1 := by
  let P := nativeAmpleProjectivePresentation X
  let M := P.ampleLineBundle
  let L := M.tensor (M.pullback d.left)
  have hM : M.IsAmple := P.ampleLineBundle_isAmple
  have hLeft : d.left ≫ d.left = 𝟙 X.carrier := congrArg Over.Hom.left hSq
  let : IsIso d.left := ⟨⟨d.left, hLeft, hLeft⟩⟩
  let : IsProper X.structureMap := X.presentation.isProper
  let : X.carrier.IsSeparated := by
    constructor
    rw [← terminal.comp_from X.structureMap]
    infer_instance
  let : X.toOver.left.IsSeparated := inferInstanceAs X.carrier.IsSeparated
  have hL : L.IsAmple := hM.tensor_of_separated (hM.pullback_of_isIso d.left)
  refine ⟨L, hL, ?_, ampleLineBundleChernClass_algebraic X L hL⟩
  have hp : lineBundleChernClass X.presentation (M.pullback d.left) =
      pullback d 2 (lineBundleChernClass X.presentation M) :=
    ChernEmbeddingIndependence.lineBundleChernClass_pullback d M
  have hId (v : X.rationalCohomology 2) : pullback (𝟙 X.toOver) 2 v = v := by
    let B := OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 2
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (B.map_id (Opposite.op X.toOver))) v
  let m := lineBundleChernClass X.presentation M
  have hSum : lineBundleChernClass X.presentation L = m + pullback d 2 m :=
    (ChernTensorAdditivity.lineBundleChernClass_tensor X.presentation M (M.pullback d.left)).trans
      (congrArg (m + ·) hp)
  have hTwice : pullback d 2 (pullback d 2 m) = m :=
    (pullback_comp_eval d d 2 m).trans ((congrArg (fun f => pullback f 2 m) hSq).trans (hId m))
  rw [hSum, map_add, hTwice, add_comm]

#print axioms exists_invariantAmpleChernClass

end
end Mumford.Betti
