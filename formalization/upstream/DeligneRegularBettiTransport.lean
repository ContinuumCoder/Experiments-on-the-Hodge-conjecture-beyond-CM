import MumfordUpstream.RationalRegularDerivedTransport
import MumfordUpstream.LerayFiberRestrictionGlobalNormalization

/-! Transporting the canonical restriction of the Deligne complex to
the regular stratum reduces to absolute Betti comparison on that
stratum. -/

namespace MumfordUpstream.DeligneRegularBettiTransport

open CategoryTheory TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open Mumford.LerayFiberRestriction
open MumfordUpstream.RationalRegularDerivedTransport
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n
private abbrev n : ℕ := 4

variable {U X V Y : TopCat.{0}} (j : U ⟶ X) (k : V ⟶ Y)
  (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
  [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]
  [LocallyPathConnectedSpace V] [StronglyLocallyContractibleSpace V] [MetrizableSpace V]
  (I : InjectiveResolution (constantRationalSheaf U)) (J : InjectiveResolution (constantRationalSheaf V))
  (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k)

/-- Naturality of the first step for the actual Deligne model, once the
ordinary Betti comparison is known on the two regular open spaces. -/
theorem firstStepToBetti_homeomorphism_of_absolute
    (s : X) (t : Y)
    (hAbs : (totalBettiSheafIso j I n).hom ≫ (H (n : ℤ)).map (regularDerivedSectionsHomeomorphism u).hom =
      Functor.singularCohomologyPullback Q u.inv n ≫ (totalBettiSheafIso k J n).hom) :
    (rationalIntersectionCohomologyHomeomorphismIso j k hj hk u e comm n (n : ℤ)).hom ≫
      firstStepToBetti k J n t = firstStepToBetti j I n s ≫ Functor.singularCohomologyPullback Q u.inv n := by
  let a := (rationalIntersectionCohomologyHomeomorphismIso j k hj hk u e comm n (n : ℤ)).hom
  let b := (untruncatedDeligneCohomologyHomeomorphismIso j k u e comm (n : ℤ)).hom
  let r := (rationalHypercohomology X (n : ℤ)).map (deligneToUntruncated j hj n)
  let r' := (rationalHypercohomology Y (n : ℤ)).map (deligneToUntruncated k hk n)
  let θ := (hypercohomology_pushforwardIso j (n : ℤ) (constantRationalComplex U)).hom
  let ψ := (hypercohomology_pushforwardIso k (n : ℤ) (constantRationalComplex V)).hom
  let c := (H (n : ℤ)).map (regularDerivedSectionsHomeomorphism u).hom
  let B := totalBettiSheafIso j I n
  let C := totalBettiSheafIso k J n
  let p := Functor.singularCohomologyPullback Q u.inv n
  have hC : c ≫ C.inv = B.inv ≫ p := by
    apply (cancel_epi B.hom).mp
    rw [← Category.assoc, hAbs, Category.assoc, C.hom_inv_id, Category.comp_id, B.hom_inv_id_assoc]
  have hR : a ≫ r' = r ≫ b := rationalIH_to_untruncatedCohomology_natural j k hj hk u e comm n (n : ℤ)
  have hB : b ≫ ψ = θ ≫ c := untruncatedDeligneCohomologyHomeomorphismIso_regular j k u e comm (n : ℤ)
  rw [firstStepToBetti_eq_canonical, firstStepToBetti_eq_canonical]
  change a ≫ r' ≫ ψ ≫ C.inv = (r ≫ θ ≫ B.inv) ≫ p
  calc
    _ = (a ≫ r') ≫ ψ ≫ C.inv := (Category.assoc a r' _).symm
    _ = r ≫ (b ≫ ψ) ≫ C.inv := by rw [hR]; simp only [Category.assoc]
    _ = r ≫ θ ≫ (c ≫ C.inv) := by rw [hB]; simp only [Category.assoc]
    _ = _ := by rw [hC]; simp only [Category.assoc]

#print axioms firstStepToBetti_homeomorphism_of_absolute

end
end MumfordUpstream.DeligneRegularBettiTransport
