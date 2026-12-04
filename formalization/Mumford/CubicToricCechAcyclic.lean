import Mumford.CubicToricSchemeCover
import OAI.AlgebraicGeometry.SheafCohomology.Cech

/-! Quasicoherent cohomology can be computed on the native maximal
affine cover without a separate separatedness assumption. Each
nonempty tuple intersection was constructed as a ray-face spectrum. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option maxHeartbeats 6600000

def tupleFace : (n : ℕ) → (Fin (n+1) → Fin 29) → NewtonFace
  | 0, f => maximalFace (f 0)
  | n+1, f => faceInter (maximalFace (f 0)) (tupleFace n (f ∘ Fin.succ))

theorem witnessNewtonFaceOpen_opens_inter (S T : NewtonFace) :
    (witnessNewtonFaceOpen S).opensRange ⊓ (witnessNewtonFaceOpen T).opensRange =
      (witnessNewtonFaceOpen (faceInter S T)).opensRange := by
  apply TopologicalSpace.Opens.ext
  exact (witnessNewtonFaceOpen_inter S T).symm

theorem witnessNewtonTuples_opens (n : ℕ) (f : Fin (n+1) → Fin 29) :
    (⨅ i, witnessNewtonMaximalOpens (f i)) =
      (witnessNewtonFaceOpen (tupleFace n f)).opensRange := by
  induction n with
  | zero => simp [tupleFace,witnessNewtonMaximalOpens]
  | succ n ih =>
    let V (j : Fin (n+2)) := witnessNewtonMaximalOpens (f j)
    have hSplit : (⨅ j, V j) = V 0 ⊓ (⨅ i : Fin (n+1), V i.succ) := by
      apply le_antisymm
      · exact le_inf (iInf_le _ 0) (le_iInf (fun i => iInf_le _ i.succ))
      · exact le_iInf (Fin.cases inf_le_left (fun i => inf_le_right.trans (iInf_le _ i)))
    change (⨅ j, V j) = _
    rw [hSplit]
    change witnessNewtonMaximalOpens (f 0) ⊓ (⨅ i, witnessNewtonMaximalOpens ((f ∘ Fin.succ) i)) = _
    rw [ih]
    exact witnessNewtonFaceOpen_opens_inter _ _

theorem witnessNewton_tuples_affine (n : ℕ) (f : Fin (n+1) → Fin 29) :
    IsAffineOpen (∏ᶜ fun i : Fin (n+1) => witnessNewtonMaximalOpens (f i)) := by
  rw [Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf,witnessNewtonTuples_opens]
  exact isAffineOpen_opensRange (witnessNewtonFaceOpen (tupleFace n f))

theorem witnessNewtonCechIntersectionsAcyclic (M : witnessNewtonScheme.Modules) [M.IsQuasicoherent] :
    Cech.VerticalComparison.TopCat.Sheaf.CechIntersectionsAcyclic witnessNewtonMaximalOpens
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj M) := by
  intro p i q
  change Subsingleton (AffineH.Projective.H
    ((Scheme.Modules.restrictFunctor (∏ᶜ fun k : Fin (p + 1) => (witnessNewtonMaximalOpens (i k))).ι).obj M)
    (q + 1))
  have : IsAffine (∏ᶜ fun k : Fin (p+1) => (witnessNewtonMaximalOpens (i k))).toScheme :=
    witnessNewton_tuples_affine p i
  exact AffineVanishing.Projective.moduleAffineHSucc_subsingleton _ q

def witnessNewtonCechComparison (M : witnessNewtonScheme.Modules) [M.IsQuasicoherent] (n : ℕ) :
    ((cechComplexFunctor witnessNewtonMaximalOpens).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj M).obj).homology (n+1) ≅
      (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) (n+1)).obj
        ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj M) :=
  Cech.Comparison.TopCat.Sheaf.cechHomologySuccIsoOfAcyclicIntersections
    witnessNewtonMaximalOpens _ witnessNewtonMaximalOpens_cover (witnessNewtonCechIntersectionsAcyclic M) n

#print axioms witnessNewton_tuples_affine
#print axioms witnessNewtonCechComparison

end
end Mumford.Cubic.Toric
