import MumfordUpstream.ProperStrictTransform
import MumfordUpstream.OpenModificationInvolution

/-! Invariant strict transforms inherit the involution of their ambient modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {X Z : Scheme.{0}} (M : OpenModification X) (a : M.Involution)
  (d : Z ⟶ X) (c : Z ⟶ Z) (hc : c ≫ d = d ≫ a.base)

include hc in
/-- The deck morphism descends to the scheme-theoretic closure defining the strict transform. -/
theorem exists_strictTransform_involution :
    ∃ f : strictTransformScheme M.toBase d M.outside ⟶ strictTransformScheme M.toBase d M.outside,
      f ≫ strictTransformInclusion M.toBase d M.outside = strictTransformInclusion M.toBase d M.outside ≫ a.global ∧
      f ≫ f = 𝟙 _ := by
  let m := M.toBase
  let s := a.global
  let p := pullback.fst m d
  let q := pullback.snd m d
  have hpq : p ≫ m = q ≫ d := pullback.condition
  have h : (p ≫ s) ≫ m = (q ≫ c) ≫ d := by
    rw [Category.assoc,a.global_over,← Category.assoc,hpq,Category.assoc,Category.assoc (f := q),hc]
  let t := pullback.lift (p ≫ s) (q ≫ c) h
  have ht : t ≫ p = p ≫ s := pullback.lift_fst _ _ _
  let V := strictTransformOffOpen m d M.outside
  have hV : Set.range (V.ι ≫ t) ⊆ Set.range V.ι := by
    rintro _ ⟨w,rfl⟩
    have hw : t (V.ι w) ∈ V := by
      change m (p (t (V.ι w))) ∈ M.outside
      have hw₁ := congrArg (fun u => u (V.ι w)) ht
      have hw₂ := congrArg (fun u => u (p (V.ι w))) a.global_over
      change p (t (V.ι w)) = s (p (V.ι w)) at hw₁
      change m (s (p (V.ι w))) = a.base (m (p (V.ι w))) at hw₂
      rw [hw₁,hw₂]
      exact a.outside _ w.property
    exact ⟨⟨t (V.ι w),hw⟩,rfl⟩
  let u := IsOpenImmersion.lift V.ι (V.ι ≫ t) hV
  let g := strictTransformParameter m d M.outside
  have hu : u ≫ g = g ≫ s := by
    change u ≫ V.ι ≫ p = (V.ι ≫ p) ≫ s
    rw [← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,ht,Category.assoc]
  have hK : g.ker ≤ (g ≫ s).ker := hu ▸ u.le_ker_comp g
  have hC : g.imageι.ker ≤ (g.imageι ≫ s).ker := by
    have hi : g.imageι.ker = g.ker := Scheme.IdealSheafData.ker_subschemeι _
    rw [Scheme.Hom.ker_comp,hi,← Scheme.Hom.ker_comp]
    exact hK
  let f := IsClosedImmersion.lift g.imageι (g.imageι ≫ s) hC
  have hf : f ≫ g.imageι = g.imageι ≫ s := IsClosedImmersion.lift_fac _ _ _
  refine ⟨f,hf,(cancel_mono g.imageι).mp ?_⟩
  rw [Category.assoc,hf,← Category.assoc,hf,Category.assoc,a.global_sq,Category.comp_id,Category.id_comp]

#print axioms exists_strictTransform_involution

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
