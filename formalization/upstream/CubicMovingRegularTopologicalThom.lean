import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicMovingRegularThom
import MumfordUpstream.CubicFamilyPointKernel

/-! The moving algebraic Thom map on the literal punctured ambient
pair used by the cubic's ordinary relative Betti cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory TopologicalSpace Set HomologicalComplex
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicRegularAmbient
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev X := ambientTop
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev A (q : CubicPlaneParameter) := cubicFamilyRegularTop q
private abbrev D (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (coefficients q.rows q.2)
private abbrev j (q : CubicPlaneParameter) := (cubicFamilyAmbientRegular q).inclusion'
private abbrev O (q : CubicPlaneParameter) : Set (U q) := j q ⁻¹' (cubicFamilyComplement q : Set ambientTop)
private abbrev W (q : CubicPlaneParameter) := TopCat.of (schemeComplexPoints (movingRegularAmbientOver q))
private abbrev e (q : CubicPlaneParameter) := movingRegularAmbientPointHomeomorph q

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))

private abbrev i := movingRegularDivisorInclusion q hJ
private abbrev B := (range (schemeComplexPoints.map (i q hJ)))ᶜ
private abbrev E := movingCubicRegularPointHomeomorph q hJ

/-- The restriction on relative cohomology from the full ambient pair
to the same pair with its two marked centers deleted. -/
def movingRegularRelativeRestriction (K : Type) [Field K] (n : ℕ) :=
  relativeSingularCohomologyMap (ModuleCat.of K K) (j q)
    (A := O q) (B := (cubicFamilyComplement q : Set X)) (fun _ hx => hx) n

include hJ in
theorem movingRegularRelativeRestriction_isIso (K : Type) [Field K] [Algebra ℚ K]
    (n : ℕ) (hn : n < 9) : IsIso (movingRegularRelativeRestriction q K n) := by
  let S := range (movingSectionAmbientPoint q.rows q.2)
  have hS : S ⊆ cubicAnalyticLocus (coefficients q.rows q.2) := by
    change range (movingSectionAmbientPoint q.rows q.2) ⊆ _
    rw [← hJ]
    intro x hx a ha
    exact ((mem_cubicProjectiveJacobianLocus _ x).mp hx a ha).1
  have hSub : (cubicFamilyComplement q : Set X) ⊆ Sᶜ := by
    intro x hx hxS
    apply hx
    rw [cubicFamilyClosedInclusion_range]
    exact hS hxS
  exact RelativeTripleLift.relativeClass_restrict_isIso_of_support_isZero
    (ModuleCat.of K K) X (fun _ hx => hSub hx) n
    (ambientFiniteSupportScalarRelative_isZero K S (finite_range _) n (by omega))
    (ambientFiniteSupportScalarRelative_isZero K S (finite_range _) (n + 1) (by omega))

/-- The excision map preserves the ordinary connecting homomorphism
from the complement, with its literal inclusion. -/
theorem movingRegularRelativeRestriction_connecting (K : Type) [Field K] (n : ℕ)
    (x : Basic.singularCohomology (ModuleCat.of K K)
      (TopCat.of (cubicFamilyComplement q : Set X)) n) :
    movingRegularRelativeRestriction q K (n + 1)
        (relativeCohomologyConnecting (ModuleCat.of K K) X (cubicFamilyComplement q : Set X) n x) =
      relativeCohomologyConnecting (ModuleCat.of K K) (U q) (O q) n
        (Functor.singularCohomologyPullback (ModuleCat.of K K)
          (subspaceMap (j q) (A := O q) (B := (cubicFamilyComplement q : Set X)) (fun _ hx => hx)) n x) :=
  ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality (ModuleCat.of K K) (j q)
    (A := O q) (B := (cubicFamilyComplement q : Set X)) (fun _ hx => hx) n) x

/-- The two actual regular relative pairs have the same complements
under the punctured ambient complex-point homeomorphism. -/
theorem movingRegularAmbientPointHomeomorph_complement : (e q) ⁻¹' B q hJ = O q := by
  ext y
  change e q y ∉ range (schemeComplexPoints.map (i q hJ)) ↔ j q y ∉ range (cubicFamilyClosedInclusion q)
  apply not_congr
  have hy : j q y ∈ range (cubicFamilyClosedInclusion q) ↔ y ∈ range (cubicFamilyRegularClosedInclusion q) := by
    constructor
    · rintro ⟨z,hz⟩
      change z.val = y.val at hz
      have hz' : z ∈ cubicFamilyOpen q := by
        change z.val ∉ range (movingSectionAmbientPoint q.rows q.2)
        rw [hz]
        exact y.property
      exact ⟨⟨z,hz'⟩,Subtype.ext hz⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,rfl⟩
  rw [hy]
  constructor
  · rintro ⟨u,hu⟩
    let x := (E q hJ).symm u
    have hx := movingRegularDivisorInclusion_points q hJ x
    rw [show E q hJ x = u from (E q hJ).apply_symm_apply u,hu] at hx
    exact ⟨x,(e q).injective hx.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨E q hJ x,movingRegularDivisorInclusion_points q hJ x⟩

private def regularAmbientSchemeRelativeIso (n : ℕ) :
    relativeSingularCohomology Q (U q) (O q) n ≅ relativeSingularCohomology Q (W q) (B q hJ) n := by
  let a : U q ≅ W q := TopCat.isoOfHomeo (e q)
  let h := movingRegularAmbientPointHomeomorph_complement q hJ
  let h₁ : MapsTo a.hom (O q) (B q hJ) := fun x hx => by
    have hp : x ∈ e q ⁻¹' B q hJ := h.symm ▸ hx
    exact hp
  let h₂ : MapsTo a.inv (B q hJ) (O q) := fun x hx => by
    have hp : e q ((e q).symm x) ∈ B q hJ := by simpa only [(e q).apply_symm_apply] using hx
    exact h ▸ (show (e q).symm x ∈ e q ⁻¹' B q hJ from hp)
  refine ⟨relativeSingularCohomologyMap Q a.inv h₂ n,relativeSingularCohomologyMap Q a.hom h₁ n,?_ ,?_⟩
  · change homologyMap (relativeSingularCochainsMap Q a.inv h₂) n ≫
      homologyMap (relativeSingularCochainsMap Q a.hom h₁) n = _
    rw [← homologyMap_comp,relativeSingularCochainsMap_comp_eq_id Q a.hom a.inv h₁ h₂ a.hom_inv_id,homologyMap_id]
  · change homologyMap (relativeSingularCochainsMap Q a.hom h₁) n ≫
      homologyMap (relativeSingularCochainsMap Q a.inv h₂) n = _
    rw [← homologyMap_comp,relativeSingularCochainsMap_comp_eq_id Q a.inv a.hom h₂ h₁ a.inv_hom_id,homologyMap_id]

variable [IsIntegral (D q).left]

/-- The ordinary complex-oriented Thom identification on the actual
topological regular pair of the moving cubic. -/
def movingRegularTopologicalThomIso : Basic.singularCohomology Q (A q) 4 ≅
    relativeSingularCohomology Q (U q) (O q) 6 := by
  let eD : A q ≅ TopCat.of (schemeComplexPoints (movingCubicRegularOver q hJ)) := TopCat.isoOfHomeo (E q hJ)
  let f := (Functor.singularCohomologyFunctor Q 4).mapIso eD.op.symm
  exact f ≪≫ movingRegularDivisorThomIso q hJ ≪≫ (regularAmbientSchemeRelativeIso q hJ 6).symm

/-- The ordinary Thom comparison with the full ambient support, via
excision at the two marked centers. -/
def movingAmbientThomIso : Basic.singularCohomology Q (A q) 4 ≅
    relativeSingularCohomology Q X (cubicFamilyComplement q : Set X) 6 :=
  movingRegularTopologicalThomIso q hJ ≪≫
    (@asIso _ _ _ _ (movingRegularRelativeRestriction q ℚ 6)
      (movingRegularRelativeRestriction_isIso q hJ ℚ 6 (by decide))).symm

#print axioms movingRegularAmbientPointHomeomorph_complement
#print axioms movingRegularRelativeRestriction_isIso
#print axioms movingRegularRelativeRestriction_connecting
#print axioms movingRegularTopologicalThomIso
#print axioms movingAmbientThomIso

end
end MumfordUpstream.CubicAmbientTopology
