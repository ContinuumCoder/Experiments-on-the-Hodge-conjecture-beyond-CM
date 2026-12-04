import MumfordUpstream.ExternalCupKoszul
import OAI.AlgebraicTopology.Kunneth.CanonicalCohomology

/-!
# External cup products and the actual Künneth projection

Identify a single exterior cup component with the corresponding summand of
the canonical rational Betti Künneth equivalence from the OpenAI sources.
-/

namespace Mumford.ExternalKunneth

noncomputable section

open OAI.AlgebraicTopology
open Mumford.ExternalCupKoszul
open Kunneth.CanonicalCohomology.Construction.CanonicalCohomologyKunneth
open scoped DirectSum TensorProduct

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) X).homology n)]
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) Y).homology n)]

private abbrev DegreePairs (n : ℕ) := Kunneth.TensorHomologyD.Construction.TensorHomology.DegreePairs n

private abbrev components (n : ℕ) (i : DegreePairs n) :=
  Betti X i.val.1 ⊗[ℚ] Betti Y i.val.2

private def inclusion (p q : ℕ) : Betti X p ⊗[ℚ] Betti Y q →ₗ[ℚ] (⨁ i, components X Y (p + q) i) :=
  DirectSum.lof ℚ (DegreePairs (p + q)) (components X Y (p + q)) ⟨(p, q), rfl⟩

/-- Recover one specified tensor component of the cohomology of the
product using the actual Künneth isomorphism. -/
def projection (p q : ℕ) : Betti (TopCat.of (X × Y)) (p + q) →ₗ[ℚ] Betti X p ⊗[ℚ] Betti Y q :=
  (DirectSum.component ℚ (DegreePairs (p + q)) (components X Y (p + q)) ⟨(p, q), rfl⟩).comp
    (canonicalCohomologyEquiv (k := ℚ) X Y (p + q)).symm.toLinearMap

/-- An external cup product of the two canonical projection pullbacks is
the inclusion of the tensor component in the Künneth decomposition. -/
theorem externalCup_eq_kunneth_inclusion (p q : ℕ) (z : Betti X p ⊗[ℚ] Betti Y q) :
    externalCup TopCat.prodFst TopCat.prodSnd p q z =
      canonicalCohomologyEquiv (k := ℚ) X Y (p + q) (inclusion X Y p q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [externalCup_tmul]
    exact (canonicalCohomologyEquiv_lof_add (k := ℚ) X Y p q a b).symm
  | add a b ha hb => simp only [map_add, ha, hb]

theorem projection_externalCup (p q : ℕ) (z : Betti X p ⊗[ℚ] Betti Y q) :
    projection X Y p q (externalCup TopCat.prodFst TopCat.prodSnd p q z) = z := by
  rw [externalCup_eq_kunneth_inclusion, projection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, inclusion, DirectSum.component.lof_self]

private theorem projection_other_component (p q : ℕ) (i : DegreePairs (p + q))
    (h : i.val ≠ (p, q)) (z : components X Y (p + q) i) :
    projection X Y p q (canonicalCohomologyEquiv (k := ℚ) X Y (p + q)
      ((DirectSum.lof ℚ (DegreePairs (p + q)) (components X Y (p + q)) i) z)) = 0 := by
  have hn : i ≠ (⟨(p, q), rfl⟩ : DegreePairs (p + q)) := fun hi => h (congrArg Subtype.val hi)
  rw [projection, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    DirectSum.component.of, dif_neg hn]

theorem projection22_externalCup40 (z : Betti X 4 ⊗[ℚ] Betti Y 0) :
    projection X Y 2 2 (externalCup TopCat.prodFst TopCat.prodSnd 4 0 z) = 0 := by
  rw [externalCup_eq_kunneth_inclusion]
  exact projection_other_component X Y 2 2 ⟨(4, 0), rfl⟩ (by decide) z

theorem projection22_externalCup31 (z : Betti X 3 ⊗[ℚ] Betti Y 1) :
    projection X Y 2 2 (externalCup TopCat.prodFst TopCat.prodSnd 3 1 z) = 0 := by
  rw [externalCup_eq_kunneth_inclusion]
  exact projection_other_component X Y 2 2 ⟨(3, 1), rfl⟩ (by decide) z

theorem projection22_externalCup13 (z : Betti X 1 ⊗[ℚ] Betti Y 3) :
    projection X Y 2 2 (externalCup TopCat.prodFst TopCat.prodSnd 1 3 z) = 0 := by
  rw [externalCup_eq_kunneth_inclusion]
  exact projection_other_component X Y 2 2 ⟨(1, 3), rfl⟩ (by decide) z

theorem projection22_externalCup04 (z : Betti X 0 ⊗[ℚ] Betti Y 4) :
    projection X Y 2 2 (externalCup TopCat.prodFst TopCat.prodSnd 0 4 z) = 0 := by
  rw [externalCup_eq_kunneth_inclusion]
  exact projection_other_component X Y 2 2 ⟨(0, 4), rfl⟩ (by decide) z

theorem externalCup_injective (p q : ℕ) :
    Function.Injective (externalCup (TopCat.prodFst : TopCat.of (X × Y) ⟶ X) TopCat.prodSnd p q) :=
  Function.LeftInverse.injective (projection_externalCup X Y p q)

/-- Nonzero tensors in distinct Künneth components give independent Betti classes. -/
theorem linearIndependent_distinct_components (n : ℕ) {ι : Type*} [Fintype ι]
    (p : ι → DegreePairs n) (hp : Function.Injective p)
    (v : ∀ i, components X Y n (p i)) (hv : ∀ i, v i ≠ 0) :
    LinearIndependent ℚ (fun i => canonicalCohomologyEquiv (k := ℚ) X Y n
      (DirectSum.lof ℚ (DegreePairs n) (components X Y n) (p i) (v i))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let E := canonicalCohomologyEquiv (k := ℚ) X Y n
  let L := (DirectSum.component ℚ (DegreePairs n) (components X Y n) (p i)).comp E.symm.toLinearMap
  let z (j : ι) := E (DirectSum.lof ℚ (DegreePairs n) (components X Y n) (p j) (v j))
  have h : (∑ j, a j • L (z j)) = 0 := by
    change (∑ j, a j • z j) = 0 at ha
    simpa only [map_sum, map_smul, map_zero] using congrArg L ha
  have hself : L (z i) = v i := by
    simp only [z, L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      DirectSum.component.lof_self]
  have hother (j : ι) (hji : j ≠ i) : L (z j) = 0 := by
    change L (E _) = 0
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [DirectSum.component.of, dite_eq_right (fun e => hji (hp e))]
  rw [Finset.sum_eq_single i] at h
  · have hm : a i • v i = 0 := by simpa only [hself] using h
    exact (smul_eq_zero.mp hm).resolve_right (hv i)
  · intro j _ hj
    rw [hother j hj, smul_zero]
  · simp

#print axioms projection_externalCup
#print axioms projection22_externalCup31
#print axioms linearIndependent_distinct_components

end

end Mumford.ExternalKunneth
