import MumfordUpstream.ProjectiveCommonOpenBettiImage
import MumfordUpstream.CompactHodgeRestrictionImage
import Mumford.OddHodgeQuotientLift

/-! Odd degree-four Tate lifting for a marked affine open is unchanged
on smooth projective compactifications carrying its involution. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford (rationalOddPart oddRestrictionQuotient)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g) := by
  simp only [res,Functor.map_comp,Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp]

private theorem oddPart_restrict {T X : CS} (u : T ⟶ X) (a : X ⟶ X) (t : T ⟶ T)
    (h : (res u).comp (res a) = (res t).comp (res u))
    (x : Basic.singularCohomology Q (schemeComplexPointsFunctor.obj X) 4) :
    res u (rationalOddPart (res a) x) = rationalOddPart (res t) (res u x) := by
  have hS : res u (res a x) = res t (res u x) := DFunLike.congr_fun h x
  simp only [rationalOddPart,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,hS]

theorem oddRestrictionTate_of_commonAffineOpen {X Y : Variety} {T : CS}
    (x : T ⟶ X.toOver) (y : T ⟶ Y.toOver)
    [IsOpenImmersion x.left] [IsOpenImmersion y.left]
    (hI : IsIntegral T.left) (hA : IsAffine T.left) (hS : Smooth T.hom)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (a : X.toOver ⟶ X.toOver) (b : Y.toOver ⟶ Y.toOver) (t : T ⟶ T)
    (ha : (res x).comp (res a) = (res t).comp (res x))
    (hb : (res y).comp (res b) = (res t).comp (res y))
    (hT : (Y.rationalHodgeClasses 2).map (oddRestrictionQuotient (res b) (res y)) = ⊤) :
    (X.rationalHodgeClasses 2).map (oddRestrictionQuotient (res a) (res x)) = ⊤ := by
  let qY := oddRestrictionQuotient (res b) (res y)
  have hR : (res x).range = (res y).range :=
    restriction_range_eq_of_commonAffineOpen x y hI hA hS 4 4 (by rw [hX]) (by rw [hY])
  have hH : (Y.rationalHodgeClasses 2).map (res y) = (X.rationalHodgeClasses 2).map (res x) :=
    compactHodgeRestrictionImage_eq_of_commonOpen y x hI hA hS 2 (by omega)
  apply top_unique
  intro z _
  obtain ⟨u,hu⟩ := z.property
  obtain ⟨v,hv⟩ : res x u ∈ (res y).range := hR ▸ LinearMap.mem_range_self (res x) u
  have hy : qY v ∈ (Y.rationalHodgeClasses 2).map qY := hT.symm ▸ Submodule.mem_top
  obtain ⟨d,hd,hq⟩ := hy
  obtain ⟨c,hc,hcx⟩ : res y d ∈ (X.rationalHodgeClasses 2).map (res x) :=
    hH ▸ ⟨d,hd,rfl⟩
  refine ⟨c,hc,Subtype.ext ?_⟩
  change res x (rationalOddPart (res a) c) = z.val
  have hq' : res y (rationalOddPart (res b) d) = res y (rationalOddPart (res b) v) :=
    congrArg Subtype.val hq
  change res x (rationalOddPart (res a) u) = z.val at hu
  rw [← hu,oddPart_restrict x a t ha c,oddPart_restrict x a t ha u, hcx,← hv,
    ← oddPart_restrict y b t hb d, ← oddPart_restrict y b t hb v]
  exact hq'

theorem oddRestrictionTate_comp {X U T : CS}
    (v : U ⟶ X) (k : T ⟶ U) (s : X ⟶ X)
    (H : Submodule ℚ (Basic.singularCohomology Q (schemeComplexPointsFunctor.obj X) 4))
    (h : H.map (oddRestrictionQuotient (res s) (res v)) = ⊤) :
    H.map (oddRestrictionQuotient (res s) (res (k ≫ v))) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a,ha⟩ := z.property
  let q := oddRestrictionQuotient (res s) (res v)
  have hq : q a ∈ H.map q := h.symm ▸ Submodule.mem_top
  obtain ⟨b,hb,hEq⟩ := hq
  refine ⟨b,hb,Subtype.ext ?_⟩
  change res (k ≫ v) (rationalOddPart (res s) b) = z.val
  change res (k ≫ v) (rationalOddPart (res s) a) = z.val at ha
  have e : res v (rationalOddPart (res s) b) = res v (rationalOddPart (res s) a) :=
    congrArg Subtype.val hEq
  rw [← ha,res_comp,LinearMap.comp_apply,LinearMap.comp_apply,e]

#print axioms oddRestrictionTate_of_commonAffineOpen
#print axioms oddRestrictionTate_comp

end
end Mumford.Betti
