import MumfordUpstream.CubicFamilyOrientation
import MumfordUpstream.CubicOddRelativeCohomology
import MumfordUpstream.RelativePointPullback

/-! The actual ambient sign preserves the two-germ kernel on the rational
relative Betti cohomology of the moving cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set
open MumfordUpstream.CubicOddRelativeCohomology
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Z (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev e : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom

private theorem sign_maps_familyComplement (q : CubicPlaneParameter) : MapsTo e (Z q)ᶜ (Z q)ᶜ := by
  intro x hx hx'
  apply hx
  rw [show Z q = _ from cubicFamilyClosedInclusion_range q] at hx' ⊢
  exact (ambientSign_mem_cubicAnalyticLocus_iff _ x).mp hx'

def cubicFamilyRelativeDeck (q : CubicPlaneParameter) (n : ℕ) :
    relativeSingularCohomology Q ambientTop (Z q)ᶜ n ⟶ relativeSingularCohomology Q ambientTop (Z q)ᶜ n :=
  relativeSingularCohomologyMap Q e (sign_maps_familyComplement q) n

def cubicFamilyRelativePointGerm (q : CubicPlaneParameter) (n : ℕ) (j : Fin 2) :
    relativeSingularCohomology Q ambientTop (Z q)ᶜ n ⟶
      (cubicFamilyRelativeSheaf q n).presheaf.stalk (movingSectionAmbientPoint q.rows q.2 j) :=
  relativeClassToPointGerm ambientTop (Z q) n (movingSectionAmbientPoint q.rows q.2 j)

/-- A class whose two ordinary relative germs vanish stays in their joint
kernel under the actual sign pullback of the ambient pair. -/
theorem cubicFamilyRelativeDeck_preserves_pointKernel (q : CubicPlaneParameter) (n : ℕ)
    (a : relativeSingularCohomology Q ambientTop (Z q)ᶜ n)
    (h : ∀ j, cubicFamilyRelativePointGerm q n j a = 0) :
    ∀ j, cubicFamilyRelativePointGerm q n j (cubicFamilyRelativeDeck q n a) = 0 := by
  intro j
  let x := movingSectionAmbientPoint q.rows q.2 j
  have hFix : e x = x := ambientSign_movingSection q.rows q.2 j
  have hTop : relativeClassToPointGerm ambientTop (Z q) n (e x) a = 0 := by
    rw [hFix]
    exact h j
  have hEq := ConcreteCategory.congr_hom (relativeClassToPointGerm_pullback e (Z q) (sign_maps_familyComplement q) n x) a
  change relativePointPullback e (Z q) (sign_maps_familyComplement q) n x
    (relativeClassToPointGerm ambientTop (Z q) n (e x) a) = _ at hEq
  rw [hTop, map_zero] at hEq
  exact hEq.symm

variable (K : Type) [Field K] [CharZero K] [Algebra ℚ K]

private abbrev openDeck (q : CubicPlaneParameter) : TopCat.of (cubicFamilyComplement q) ⟶ TopCat.of (cubicFamilyComplement q) :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap e (sign_maps_familyComplement q)

/-- For each moving cubic the odd degree-five complement cohomology is
identified by the actual connecting map with odd degree-six relative cohomology. -/
def cubicFamilyOddRelativeEquiv (q : CubicPlaneParameter) :
    negativeSubmodule (Functor.singularCohomologyPullback (ModuleCat.of K K) (openDeck q) 5).hom ≃ₗ[K]
      negativeSubmodule (relativeSingularCohomologyMap (ModuleCat.of K K) e (sign_maps_familyComplement q) 6).hom :=
  compactAmbientOddRelativeEquiv (Z q)ᶜ (sign_maps_familyComplement q) K

#print axioms cubicFamilyRelativeDeck_preserves_pointKernel
#print axioms cubicFamilyOddRelativeEquiv

end

end MumfordUpstream.CubicAmbientTopology
