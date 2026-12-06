import MumfordUpstream.CubicNewtonCartierLogQuasicoherent
import OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

/-! From signed Čech equations on the actual Newton face cover to
vanishing cohomology of its Cartier logarithmic sheaf. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev X := witnessNewtonScheme
private abbrev U := witnessNewtonMaximalOpens
private abbrev A (q : ℕ) := (SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms q)
private abbrev G (q : ℕ) := (A q).obj

theorem newtonCartierCechExactness_implies_cohomologyZero (q n : ℕ)
    (hNative : ∀ c : AbelianCechCochain (G q) U (n+1), abelianCechDelta _ _ (n+1) c = 0 →
      ∃ b : AbelianCechCochain (G q) U n, abelianCechDelta _ _ n b = c) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) (n+1)).obj (A q)) := by
  let F := G q
  let K := (cechComplexFunctor U).obj F
  have hPrev : (ComplexShape.up ℕ).prev (n+1) = n := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hNext : (ComplexShape.up ℕ).next (n+1) = n+2 := (ComplexShape.up ℕ).next_eq' (by rfl)
  have hExact : K.ExactAt (n+1) := by
    rw [K.exactAt_iff' n (n+1) (n+2) hPrev hNext, ShortComplex.ab_exact_iff]
    intro x hx
    change K.d (n+1) (n+2) x = 0 at hx
    let c := abelianCechCoordinates F U (n+1) x
    have hc : abelianCechDelta F U (n+1) c = 0 := by
      rw [← abelianCechCoordinates_d,hx,map_zero]
    obtain ⟨b,hb⟩ := hNative c hc
    let y := (abelianCechCoordinates F U n).symm b
    refine ⟨y,?_⟩
    change K.d n (n+1) y = x
    apply (abelianCechCoordinates F U (n+1)).injective
    rw [abelianCechCoordinates_d, AddEquiv.apply_symm_apply, hb]
  exact hExact.isZero_homology.of_iso (newtonExceptionalLogCechComparison q n).symm

#print axioms newtonCartierCechExactness_implies_cohomologyZero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
