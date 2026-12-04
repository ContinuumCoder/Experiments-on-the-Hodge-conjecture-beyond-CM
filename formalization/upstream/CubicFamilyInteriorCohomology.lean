import MumfordUpstream.CubicFamilyRegularTopology
import MumfordUpstream.LerayFiberRestriction

/-! Interior Betti cohomology of the actual regular open of the
moving compact cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Topology Set
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CompactPunctureGerms
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

private abbrev U (q : CubicPlaneParameter) := cubicFamilyRegularTop q
private abbrev j (q : CubicPlaneParameter) := cubicFamilyOpenInclusion q
private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
  range (movingSectionAmbientPoint q.rows q.2))

local instance : CompactSpace (cubicFamilyTop q) := by
  let _ : CompactSpace CompactAmbient := compactAmbient_compactSpace
  exact isCompact_iff_compactSpace.mp (isClosed_cubicAnalyticLocus _).isCompact

local instance : T2Space (cubicFamilyTop q) := by
  let _ : T2Space CompactAmbient := compactAmbient_t2Space
  change T2Space (CubicFamilyFibre q)
  infer_instance

local instance : MetrizableSpace (U q) := by
  let _ : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  change MetrizableSpace (cubicFamilyOpen q)
  infer_instance

private def I : InjectiveResolution (constantRationalSheaf (U q)) :=
  injectiveResolution (constantRationalSheaf (U q))

/-- The two actual singular section points regarded inside their own
compact cubic fiber. -/
def cubicFamilySingularFibrePoint (i : Fin 2) : cubicFamilyTop q := by
  let a := movingSectionAmbientPoint q.rows q.2 i
  have h : a ∈ cubicProjectiveJacobianLocus (coefficients q.rows q.2) := hJ.symm ▸ mem_range_self i
  exact ⟨a,fun b hb => ((mem_cubicProjectiveJacobianLocus _ a).mp h b hb).1⟩

theorem cubicFamilySingularFibrePoint_ne :
    cubicFamilySingularFibrePoint q hJ 0 ≠ cubicFamilySingularFibrePoint q hJ 1 :=
  fun h => movingSectionAmbientPoints_ne q (congrArg Subtype.val h)

private theorem not_mem_regular_iff (s : cubicFamilyTop q) :
    s ∉ cubicFamilyOpen q ↔ s = cubicFamilySingularFibrePoint q hJ 0 ∨
      s = cubicFamilySingularFibrePoint q hJ 1 := by
  change ¬(s.val ∉ range (movingSectionAmbientPoint q.rows q.2)) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl (Subtype.ext hi.symm)
    · exact Or.inr (Subtype.ext hi.symm)
  · intro h
    rcases h with rfl | rfl
    · exact mem_range_self 0
    · exact mem_range_self 1

/-- Canonical restriction from the actual compact Deligne complex to
ordinary degree-four Betti cohomology of the regular cubic. -/
def cubicFamilyIH4ToRegularBetti : cubicFamilyIntersectionCohomology q 4 ⟶
    Basic.singularCohomology Q (U q) 4 := by
  let _ : StronglyLocallyContractibleSpace (U q) :=
    cubicFamilyRegular_stronglyLocallyContractible q (le_of_eq hJ)
  let _ : LocallyPathConnectedSpace (U q) := inferInstance
  exact firstStepToBetti (j q) (I q) 4 (cubicFamilySingularFibrePoint q hJ 0)

theorem cubicFamilyIH4ToRegularBetti_injective :
    Function.Injective (cubicFamilyIH4ToRegularBetti q hJ).hom := by
  let _ : StronglyLocallyContractibleSpace (U q) :=
    cubicFamilyRegular_stronglyLocallyContractible q (le_of_eq hJ)
  let _ : LocallyPathConnectedSpace (U q) := inferInstance
  exact firstStepToBetti_injective (j q) (I q) 4 (cubicFamilySingularFibrePoint q hJ 0)

/-- The range of the intrinsic restriction is the image of actual
compact supports on the regular open. -/
theorem cubicFamilyIH4ToRegularBetti_range_eq_compactSupport :
    (cubicFamilyIH4ToRegularBetti q hJ).hom.range = (compactSupportedCohomologyForget Q (U q) 4).hom.range := by
  let _ : StronglyLocallyContractibleSpace (U q) :=
    cubicFamilyRegular_stronglyLocallyContractible q (le_of_eq hJ)
  let _ : LocallyPathConnectedSpace (U q) := inferInstance
  let a := cubicFamilySingularFibrePoint q hJ 0
  let b := cubicFamilySingularFibrePoint q hJ 1
  rw [compactSupport_range_eq_two_germ_kernel (cubicFamilyOpen q) a b
    (cubicFamilySingularFibrePoint_ne q hJ) (not_mem_regular_iff q hJ) 4]
  apply Submodule.ext
  intro x
  change x ∈ (firstStepToBetti (j q) (I q) 4 a).hom.range ↔
    x ∈ (bettiNeighborhoodGerm (j q) 4 a).hom.ker ⊓
      (bettiNeighborhoodGerm (j q) 4 b).hom.ker
  rw [firstStepToBetti_range_iff_all_germs_zero]
  constructor
  · intro h
    exact ⟨h a,h b⟩
  · intro h s
    by_cases hs : s ∈ cubicFamilyOpen q
    · exact bettiNeighborhoodGerm_of_open_image (j q) (cubicFamilyOpenInclusion_isOpenEmbedding q)
        (I q) 4 (by decide) ⟨s,hs⟩ x
    · rcases (not_mem_regular_iff q hJ s).mp hs with rfl | rfl
      · exact h.1
      · exact h.2

def cubicFamilyIH4InteriorEquiv : cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ]
    (compactSupportedCohomologyForget Q (U q) 4).hom.range :=
  LinearEquiv.ofInjective (cubicFamilyIH4ToRegularBetti q hJ).hom
    (cubicFamilyIH4ToRegularBetti_injective q hJ) ≪≫ₗ
      LinearEquiv.ofEq _ _ (cubicFamilyIH4ToRegularBetti_range_eq_compactSupport q hJ)

#print axioms cubicFamilyIH4ToRegularBetti_injective
#print axioms cubicFamilyIH4InteriorEquiv

end
end MumfordUpstream.CubicAmbientTopology

