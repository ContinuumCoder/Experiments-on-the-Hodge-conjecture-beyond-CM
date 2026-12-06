import MumfordUpstream.InvariantBlowupInvolution
import MumfordUpstream.PrincipalIdealSheafProductFactors

/-! Invariant blowups dominating a given blowup, including intersecting orbit centers. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.Data.Construction
open Locally.PrincipalIdealSheaf.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The blowup of a product dominates the blowup of either factor, even
where the two centers meet. -/
theorem exists_blowupProduct_lift_left {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIJ : I * J ≠ ⊥) :
    ∃ q : globalBlowup (I * J) hIJ ⟶ globalBlowup I hI,
      q ≫ globalBlowupToBase I hI = globalBlowupToBase (I * J) hIJ := by
  let π := globalBlowupToBase (I * J) hIJ
  have hi : I.comap π ≠ ⊥ :=
    GlobalBlowup.Nonzero.Construction.globalBlowup_totalIdeal_ne_bot _ I hIJ hI
  have hj : J.comap π ≠ ⊥ :=
    GlobalBlowup.Nonzero.Construction.globalBlowup_totalIdeal_ne_bot _ J hIJ hJ
  have hP : LocallyPrincipalIdealSheaf (I.comap π * J.comap π) := by
    rw [← IdealSheaf.ProductPullback.Construction.idealSheaf_comap_mul]
    exact Global.ExceptionalPrincipality.Construction.globalBlowup_center_locallyPrincipal _ hIJ
  exact ⟨GlobalBlowup.Local.Construction.globalBlowupUniversalLift I hI π hi
      (locallyPrincipalIdealSheaf_left_factor _ _ hi hj hP),
    GlobalBlowup.Local.Construction.globalBlowupUniversalLift_over I hI π hi _⟩

/-- Every blowup avoiding an invariant marked open is dominated by an
actual equivariant blowup which preserves that open. -/
theorem exists_equivariantBlowup_dominates_markedBlowup {X : Scheme}
    [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ X) (hs : s ≫ s = 𝟙 X) (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (O : X.Opens) (hO : O ≤ I.support.compl) (hMaps : Set.MapsTo s O O)
    (s₀ : O.toScheme ⟶ O.toScheme) (hS : s₀ ≫ O.ι = O.ι ≫ s) :
    let K := I * I.comap s
    ∃ (hK : K ≠ ⊥) (q : globalBlowup K hK ⟶ globalBlowup I hI)
      (v : O.toScheme ⟶ globalBlowup K hK) (t : globalBlowup K hK ⟶ globalBlowup K hK),
      q ≫ globalBlowupToBase I hI = globalBlowupToBase K hK ∧
      IsOpenImmersion v ∧ IsPullback (𝟙 O.toScheme) v O.ι (globalBlowupToBase K hK) ∧
      t ≫ globalBlowupToBase K hK = globalBlowupToBase K hK ≫ s ∧
      t ≫ t = 𝟙 _ ∧ v ≫ t = s₀ ≫ v := by
  obtain ⟨hK,hInv,hOK⟩ := invariantOrbitCenter s hs I hI O hO hMaps
  have hJ : I.comap s ≠ ⊥ := by
    intro h
    apply hK
    rw [h, Scheme.IdealSheafData.mul_bot]
  obtain ⟨q,hq⟩ := exists_blowupProduct_lift_left I (I.comap s) hI hJ hK
  obtain ⟨v,t,hv,hPull,ht,hSq,hvSign⟩ :=
    exists_marked_involutionLift_globalBlowup s hs _ hK hInv O hOK s₀ hS
  exact ⟨hK,q,v,t,hq,hv,hPull,ht,hSq,hvSign⟩

#print axioms exists_blowupProduct_lift_left
#print axioms exists_equivariantBlowup_dominates_markedBlowup

end
end MumfordUpstream
