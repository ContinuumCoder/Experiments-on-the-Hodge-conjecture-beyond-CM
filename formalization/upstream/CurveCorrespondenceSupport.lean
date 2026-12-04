import MumfordUpstream.CurveCorrespondence
import MumfordUpstream.SupportedPushforward

/-! # Support of the action of an algebraic correspondence

A codimension `m + p` cycle on a smooth projective `m`-fold times the
target acts from middle degree `m` to degree `m + 2p`. Its image has
geometric coniveau at least `p`. The curve-to-fivefold action used in
the support argument has its original formulation below.
-/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits
open Mumford.Coniveau
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def kernelSupport {P : Variety} {r : ℕ} (z : RationalDimensionCycle P r) : Support P r where
  index := z.support
  codimension := fun _ => r
  codimension_ge := fun _ => le_rfl
  component := fun i => i.1

private theorem cast_relativeInclusion_mem_supported {P : Variety} {S : Set P.analyticSpace} {m n : ℕ}
    (h : m = n) (c : relativeSingularCohomology (ModuleCat.of ℚ ℚ) (TopCat.of P.analyticSpace) Sᶜ m) :
    cast (congrArg (fun i => (P.rationalCohomology i : Type)) h)
      (relativeCohomologyInclusion (ModuleCat.of ℚ ℚ) (TopCat.of P.analyticSpace) Sᶜ m c) ∈
        supportedCohomology P S n := by
  cases h
  exact ⟨c, rfl⟩

private theorem class_mem_kernelSupport {P : Variety} {r : ℕ} (z : RationalDimensionCycle P r) :
    P.rationalCycleClass r z ∈ supportedCohomology P (kernelSupport z).points (r + r) := by
  rw [P.rationalCycleClass_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  have hsub : Set.range D.analyticInclusion ⊆ (kernelSupport z).points := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨D, hD⟩, hx⟩
  apply supportedCohomology_mono P hsub (r + r)
  exact cast_relativeInclusion_mem_supported (two_mul r) D.rationalSupportedCycleClass

/-- A codimension `dim C + p` cycle on the actual smooth projective product
of the source and target, with its proper second projection. -/
structure MiddleCorrespondence (C X : Variety) (p : ℕ) where
  product : Variety
  first : product.toOver ⟶ C.toOver
  second : product.toOver ⟶ X.toOver
  isProduct : IsLimit (BinaryFan.mk first second)
  properSecond : AlgebraicGeometry.IsProper second.left
  productDimension : product.complexDimension = C.complexDimension + X.complexDimension
  cycle : RationalDimensionCycle product (C.complexDimension + p)

namespace MiddleCorrespondence

variable {C X : Variety} {p : ℕ} (Γ : MiddleCorrespondence C X p)

private abbrev codimension := C.complexDimension + p
private abbrev targetDegree := C.complexDimension + 2 * p
private abbrev cupDegree := C.complexDimension + (C.complexDimension + p + (C.complexDimension + p))
private abbrev complementDegree := 2 * X.complexDimension - (C.complexDimension + 2 * p)

private theorem topDegree_product
    (h : targetDegree (C := C) (p := p) ≤ 2 * X.complexDimension) :
    cupDegree (C := C) (p := p) + complementDegree (C := C) (X := X) (p := p) =
      2 * Γ.product.complexDimension := by
  rw [Γ.productDimension]
  dsimp only [targetDegree, cupDegree, complementDegree] at h ⊢
  omega

private def cupKernel : C.rationalCohomology C.complexDimension →ₗ[ℚ]
    Γ.product.rationalCohomology (cupDegree (C := C) (p := p)) :=
  (((singularCohomologyCup (R := ℚ) (TopCat.of Γ.product.analyticSpace) C.complexDimension
    (codimension (C := C) (p := p) + codimension (C := C) (p := p))).flip
    (Γ.product.rationalCycleClass (codimension (C := C) (p := p)) Γ.cycle)).comp
      (pullback Γ.first C.complexDimension))

/-- The ordinary action is cup with the Betti cycle class and pushforward
along the second projection. Above the top degree the target is zero. -/
def forward : C.rationalCohomology C.complexDimension →ₗ[ℚ]
    X.rationalCohomology (C.complexDimension + 2 * p) :=
  if h : targetDegree (C := C) (p := p) ≤ 2 * X.complexDimension then
    (pushforward Γ.second (cupDegree (C := C) (p := p)) (targetDegree (C := C) (p := p))
      (complementDegree (C := C) (X := X) (p := p)) (topDegree_product Γ h)
      (by dsimp only [targetDegree, complementDegree] at h ⊢; omega)).comp (cupKernel Γ)
  else 0

private theorem codimension_projection_bound :
    p + Γ.product.complexDimension ≤ codimension (C := C) (p := p) + X.complexDimension := by
  rw [Γ.productDimension]
  dsimp only [codimension]
  omega

/-- The union of the proper images of the irreducible cycle supports has
codimension at least `p` in the target. -/
def imageSupport : Support X p :=
  Support.properImage Γ.second Γ.properSecond (kernelSupport Γ.cycle) (codimension_projection_bound Γ)

/-- The projected algebraic support is a common support for the image of
the middle-degree action, for odd and even `dim C`. -/
theorem forward_mem_supportedCohomology (a : C.rationalCohomology C.complexDimension) :
    Γ.forward a ∈ supportedCohomology X Γ.imageSupport.points (C.complexDimension + 2 * p) := by
  by_cases h : C.complexDimension + 2 * p ≤ 2 * X.complexDimension
  · let r := codimension (C := C) (p := p)
    let k := cupDegree (C := C) (p := p)
    have hs : cupKernel Γ a ∈ supportedCohomology Γ.product (kernelSupport Γ.cycle).points k :=
      cup_right_mem_supportedCohomology Γ.product C.complexDimension (r + r)
        (pullback Γ.first C.complexDimension a) (class_mem_kernelSupport Γ.cycle)
    simp only [forward, dite_eq_left h, LinearMap.comp_apply]
    exact pushforward_transports_supportedCohomology_in_degree Γ.second _ _ _ (topDegree_product Γ h) _
      (kernelSupport Γ.cycle).isClosed_points Γ.imageSupport.isClosed_points
      (Support.mapsTo_properImage Γ.second Γ.properSecond _ (codimension_projection_bound Γ)) hs
  · have hz : Subsingleton (X.rationalCohomology (C.complexDimension + 2 * p)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (X.singularCohomology_isZero_above_dimension _ (Nat.lt_of_not_ge h))
    rw [hz.elim (Γ.forward a) 0]
    exact Submodule.zero_mem _

/-- The image of the actual middle-degree correspondence has geometric
coniveau at least `p`. -/
theorem forward_mem_geometricConiveau (a : C.rationalCohomology C.complexDimension) :
    Γ.forward a ∈ geometricConiveau X p (C.complexDimension + 2 * p) :=
  (le_iSup (fun T : Support X p => supportedCohomology X T.points (C.complexDimension + 2 * p)) Γ.imageSupport)
    (Γ.forward_mem_supportedCohomology a)

/-- The whole image is contained in the claimed coniveau submodule. -/
theorem forward_range_le_geometricConiveau :
    Γ.forward.range ≤ geometricConiveau X p (C.complexDimension + 2 * p) := by
  rintro _ ⟨a, rfl⟩
  exact Γ.forward_mem_geometricConiveau a

end MiddleCorrespondence

namespace CurveCorrespondence

variable {C X : Variety} (Z : CurveCorrespondence C X)

/-- Every action of an actual curve correspondence into degree five has
geometric coniveau at least two. -/
theorem forward_mem_coniveau_two (hf : AlgebraicGeometry.IsProper Z.second.left)
    (a : C.rationalCohomology 1) : Z.forward a ∈ geometricConiveau X 2 5 := by
  have hcup := cup_right_mem_supportedCohomology Z.product 1 6
    (pullback Z.first 1 a) (class_mem_kernelSupport Z.cycle)
  have hp : 7 + 5 = 2 * Z.product.complexDimension := by simp [Z.productDimension]
  have hq : 5 + 5 = 2 * X.complexDimension := by simp [Z.targetDimension]
  exact pushforward_preserves_geometricConiveau Z.second hf 7 hp hq
    (by simp [Z.productDimension, Z.targetDimension])
    ((le_iSup (fun T : Support Z.product 3 => supportedCohomology Z.product T.points 7) (kernelSupport Z.cycle)) hcup)

#print axioms forward_mem_coniveau_two

end CurveCorrespondence

#print axioms MiddleCorrespondence.forward_mem_geometricConiveau
#print axioms MiddleCorrespondence.forward_mem_supportedCohomology
#print axioms MiddleCorrespondence.forward_range_le_geometricConiveau

end

end Mumford.Betti
