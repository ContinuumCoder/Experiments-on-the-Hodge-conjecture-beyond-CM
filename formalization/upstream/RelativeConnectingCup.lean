import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCupCohomology
import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCochainHomotopy
import OAI.AlgebraicTopology.Duality.Poincare.ConnectingRepresentatives

/-! The relative connecting map applied to a product with an extending class. -/

namespace MumfordUpstream

open CategoryTheory Set
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.ConnectingRepresentatives
open OAI.AlgebraicTopology.Products

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {F : Type} [CommRing F]

theorem relativeConnecting_class_of_lift (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c : Representatives.singularCocycles (ModuleCat.of F F) (TopCat.of A) n)
    (b : (Basic.singularCochains (ModuleCat.of F F) X).X n)
    (a : Representatives.cochainCocycles
      (RelativeSequence.relativeSingularCochains (ModuleCat.of F F) X A) (n + 1))
    (hb : (RelativeSequence.subspaceCochainRestriction (ModuleCat.of F F) X A).f n b = c.val)
    (ha : (RelativeSequence.relativeCochainInclusion (ModuleCat.of F F) X A).f (n + 1) a.val =
      (Basic.singularCochains (ModuleCat.of F F) X).d n (n + 1) b) :
    RelativeSequence.relativeCohomologyConnecting (ModuleCat.of F F) X A n
        (Representatives.singularClass (ModuleCat.of F F) (TopCat.of A) n c) =
      Representatives.cochainClass
        (RelativeSequence.relativeSingularCochains (ModuleCat.of F F) X A) (n + 1) a :=
  cohomologyConnecting_eq_of_lift
    (RelativeSequence.relativeCochainSequence (ModuleCat.of F F) X A)
    (RelativeSequence.relativeCochainSequence_shortExact (ModuleCat.of F F) X A) n c b a hb ha

local notation "Q" => ModuleCat.of F F

/-- The cohomology connecting map is a right module map over classes
from the ambient space. The degree transport has no additional sign. -/
theorem relativeConnecting_cup_restrict (X : TopCat.{0}) (A : Set X) (p q : ℕ)
    (u : Basic.singularCohomology Q (TopCat.of A) p)
    (v : Basic.singularCohomology Q X q) :
    RelativeSequence.relativeCohomologyConnecting Q X A (p + q)
      (CupCohomology.singularCohomologyCup (TopCat.of A) p q u
        (RelativeSequence.subspaceCohomologyRestriction Q X A q v)) =
      RelativeCupCohomology.Cycles.relativeCohomologyCast Q X A
        (by omega : (p + 1) + q = p + q + 1)
        (RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup X A (p + 1) q
          (RelativeSequence.relativeCohomologyConnecting Q X A p u) v) := by
  obtain ⟨a,rfl⟩ := Representatives.singularClass_surjective Q (TopCat.of A) p u
  obtain ⟨b,rfl⟩ := Representatives.singularClass_surjective Q X q v
  let M := Basic.singularCochains Q X
  let N := Basic.singularCochains Q (TopCat.of A)
  let R := RelativeSequence.relativeSingularCochains Q X A
  let i := RelativeSequence.relativeCochainInclusion Q X A
  let f := RelativeSequence.subspaceCochainRestriction Q X A
  have hsurj : Function.Surjective (f.f p) := (ModuleCat.epi_iff_surjective (f.f p)).mp inferInstance
  obtain ⟨ac,hac⟩ := hsurj a.val
  have hda : f.f (p + 1) (M.d p (p + 1) ac) = 0 := by
    rw [← show N.d p (p + 1) (f.f p ac) = f.f (p + 1) (M.d p (p + 1) ac) from
      ConcreteCategory.congr_hom (f.comm p (p + 1)) ac, hac]
    exact (Representatives.mem_cochainCocycles_iff N p a.val).mp a.property
  have hrange : M.d p (p + 1) ac ∈ LinearMap.range (i.f (p + 1)).hom := by
    rw [RelativeSequence.relativeCochainInclusion_range]
    exact hda
  obtain ⟨r,hr⟩ := hrange
  let ar : Representatives.cochainCocycles R (p + 1) := ⟨r, by
    rw [Representatives.mem_cochainCocycles_iff]
    apply RelativeCochainHomotopy.Cohomology.relativeCochainInclusion_injective Q X A (p + 1 + 1)
    rw [map_zero, ← show M.d (p + 1) (p + 1 + 1) (i.f (p + 1) r) =
      i.f (p + 1 + 1) (R.d (p + 1) (p + 1 + 1) r) from
      ConcreteCategory.congr_hom (i.comm (p + 1) (p + 1 + 1)) r, hr]
    exact ConcreteCategory.congr_hom (M.d_comp_d p (p + 1) (p + 1 + 1)) ac⟩
  have hBoundary := relativeConnecting_class_of_lift
    X A p a ac ar hac hr
  let b' := RepresentativesNaturality.cochainCocycleMap f q b
  have hRestrict : RelativeSequence.subspaceCohomologyRestriction Q X A q
      (Representatives.singularClass Q X q b) =
      Representatives.singularClass Q (TopCat.of A) q b' :=
    RepresentativesNaturality.cochainClass_naturality f q b
  rw [hBoundary,hRestrict,CupCohomology.singularCohomologyCup_class_class,
    RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup_class_class,
    RelativeCupCohomology.Cycles.relativeCohomologyCast_class]
  let mul : Q →ₗ[F] Q →ₗ[F] Q := LinearMap.mul F F
  let ab := CupCohomology.cocycleCupWith (TopCat.toSSet.obj (TopCat.of A)) mul p q a b'
  let rb := RelativeCupCohomology.Cycles.relativeAbsoluteCocycleCupWith X A mul (p + 1) q ar b
  let rb' := RelativeCupCohomology.Cycles.relativeCocycleCast Q X A
    (by omega : (p + 1) + q = p + q + 1) rb
  change RelativeSequence.relativeCohomologyConnecting Q X A (p + q)
    (Representatives.singularClass Q (TopCat.of A) (p + q) ab) =
      Representatives.cochainClass R (p + q + 1) rb'
  apply relativeConnecting_class_of_lift X A (p + q)
    ab (Cup.singularCup X ac b.val) rb'
  · change f.f (p + q) (Cup.cupWith (TopCat.toSSet.obj X) mul ac b.val) =
      Cup.cupWith (TopCat.toSSet.obj (TopCat.of A)) mul a.val (f.f q b.val)
    unfold f RelativeSequence.subspaceCochainRestriction
    rw [RelativeCup.Cycles.cupWith_singularPullback, hac]
  · rw [RelativeCupCohomology.Cycles.relativeCocycleCast_val,
      RelativeCup.Cycles.relativeCochainCast_inclusion,
      RelativeCupCohomology.Cycles.relativeAbsoluteCocycleCupWith_val,
      RelativeCup.Cycles.relativeAbsoluteCupWith_inclusion]
    change Cup.cochainCast (TopCat.toSSet.obj X) Q
      (by omega : (p + 1) + q = p + q + 1)
      (Cup.cupWith (TopCat.toSSet.obj X) mul (i.f (p + 1) r) b.val) =
      M.d (p + q) (p + q + 1) (Cup.cupWith (TopCat.toSSet.obj X) mul ac b.val)
    have hb := (Representatives.mem_cochainCocycles_iff M q b.val).mp b.property
    rw [Cup.cupWith_coboundary,hr,hb]
    simp
    rfl

#print axioms relativeConnecting_cup_restrict

end
end MumfordUpstream
