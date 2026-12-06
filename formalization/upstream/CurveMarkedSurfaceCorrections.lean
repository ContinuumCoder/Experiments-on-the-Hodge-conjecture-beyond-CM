import MumfordUpstream.CurveMarkedOpenLeray
import MumfordUpstream.CurveFiniteSurfaceCoverSum
import MumfordUpstream.CurveSurfaceCorrectionParabolicQuotient

/-! Compact surface corrections remove an odd class on the actual marked
open once their coefficient maps split onto the image of restriction. -/

namespace MumfordUpstream.CurveMarkedSurfaceCorrections

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.FiniteDirectImage Mumford.CurveConstantExtension
open Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveCoverOpenNormalization MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CurveCoverCompactImage
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev QMod := ModuleCat.{0} ℚ
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory QMod := HasDerivedCategory.standard _
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev H (X : TopCat.{0}) := rationalHypercohomology X
private abbrev C5 (X : TopCat.{0}) := rationalSheafCohomology X 5 (constantRationalSheaf X)
private abbrev opTop {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V

/-- The ordinary odd projection for a geometric sign. -/
def oddCohomologyProjection {X : TopCat.{0}} (s : X ⟶ X) (hs : Topology.IsOpenEmbedding s) :
    C5 X →ₗ[ℚ] C5 X :=
  (2 : ℚ)⁻¹ • (LinearMap.id - (restrictCohomology s hs 5).hom)

private theorem oddCohomologyProjection_eq_of_odd {X : TopCat.{0}}
    (s : X ⟶ X) (hs : Topology.IsOpenEmbedding s) (x : C5 X)
    (hx : restrictCohomology s hs 5 x = -x) :
    oddCohomologyProjection s hs x = x := by
  change (2 : ℚ)⁻¹ • (x - (restrictCohomology s hs 5).hom x) = x
  rw [show (restrictCohomology s hs 5).hom x = -x from hx,sub_neg_eq_add,← two_smul ℚ,smul_smul]
  norm_num

variable {X B M : TopCat.{0}} {V : Opens B} (f : X ⟶ B)
private abbrev X₀ := (Opens.map f).obj V
private abbrev f₀ := restrictedMap f V
private abbrev K := directImageConstant (f₀ f (V := V))
private abbrev ρ := restrictCohomology (X₀ f (V := V)).inclusion' (X₀ f (V := V)).isOpenEmbedding 5

private abbrev coefficient (C : CompactSurfaceCover V)
    (u : (directImageConstant C.ν)⟦(-4 : ℤ)⟧ ⟶ K f) :=
  finiteCoverSurfaceCoefficient C.ν (finiteCover_isClosedMap C.covering C.finiteFibres) C.finiteFibres u

/-- If the surface coefficient maps split onto the actual degree-four
restriction image of the odd part, compact classes on the covering
curves remove the remaining restriction to the marked open. -/
theorem exists_surfaceCorrections_zero_on_markedOpen
    (i : M ⟶ opTop (X₀ f (V := V))) (hi : Topology.IsOpenEmbedding i)
    (s : opTop (X₀ f (V := V)) ⟶ opTop (X₀ f (V := V))) (hs : Topology.IsOpenEmbedding s)
    (hs₀ : s ≫ f₀ f (V := V) = f₀ f (V := V))
    {I : Type} [Fintype I] (C : I → CompactSurfaceCover V)
    (u : ∀ i, (directImageConstant (C i).ν)⟦(-4 : ℤ)⟧ ⟶ K f)
    (r : directImageConstant f ⟶ ((t B).truncLE 4).obj (directImageConstant f))
    (hr : ((t B).truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    (hAff : IsIso ((firstStepToDegreeOne (opTop V) 4).app (directImageConstant (i ≫ f₀ f (V := V)))))
    (x : C5 X)
    (hx : lerayEdge (f₀ f (V := V)) 5 (ρ f (V := V) x) = 0)
    (hOdd : restrictCohomology s hs 5 (ρ f (V := V) x) = -(ρ f (V := V) x))
    (split :
      let a := sourceRestrictionImageQuotient i (f₀ f (V := V))
        (𝟙 _ - sourceOverEndomorphism (f₀ f (V := V)) s hs₀)
      ∃ σ : ∀ i, _ ⟶ (C i).coefficient,
        ∑ i, σ i ≫ coefficient f (C i) (u i) ≫ a = 𝟙 _) :
    ∃ z : ∀ i, (C i).cohomology,
      restrictCohomology i hi 5 ((ρ f (V := V) x) -
        ∑ i, oddCohomologyProjection s hs (compactSurfaceCoverAction f (C i) (u i) (z i))) = 0 := by
  let φ := f₀ f (V := V)
  let e := 𝟙 _ - sourceOverEndomorphism φ s hs₀
  let a := sourceRestrictionImageQuotient i φ e
  change ∃ σ : ∀ i, _ ⟶ (C i).coefficient, ∑ i, σ i ≫ coefficient f (C i) (u i) ≫ a = 𝟙 _ at split
  obtain ⟨σ,hσ⟩ := split
  obtain ⟨z,w,hw,hW,_⟩ := exists_finiteSurfaceCorrection_firstLeray f C u r hr a σ hσ x hx
  let y := ∑ i, compactSurfaceCoverAction f (C i) (u i) (z i)
  let d := ρ f (V := V) x - y
  let res := restrictCohomology i hi 5
  have hv := sourceRestriction_zero_of_firstLeray_image i φ hi e hAff w hW
  have hnorm := sourceOverEndomorphism_difference φ s hs₀ hs (firstStepInclusion (K f) 5 w)
  change (hypercohomology_pushforwardIso φ 5 (constantRationalComplex (opTop (X₀ f (V := V))))).hom
      ((H (opTop V) 5).map e (firstStepInclusion (K f) 5 w)) =
        lerayStepOne φ 5 w - restrictCohomology s hs 5 (lerayStepOne φ 5 w) at hnorm
  have hd : res (d - restrictCohomology s hs 5 d) = 0 := by
    rw [hw] at hnorm
    exact (congrArg (fun a => res a) hnorm).symm.trans hv
  let op := oddCohomologyProjection s hs
  have hC : res (op d) = 0 := by
    change res.hom ((2 : ℚ)⁻¹ • (d - restrictCohomology s hs 5 d)) = 0
    rw [map_smul,show res.hom (d - restrictCohomology s hs 5 d) = 0 from hd,smul_zero]
  change res.hom (op (ρ f (V := V) x - ∑ i,
    compactSurfaceCoverAction f (C i) (u i) (z i))) = 0 at hC
  rw [map_sub,map_sum,show op (ρ f (V := V) x) = _ from oddCohomologyProjection_eq_of_odd s hs _ hOdd] at hC
  exact ⟨z,hC⟩

#print axioms exists_surfaceCorrections_zero_on_markedOpen

/-- The marked restriction is removed using the parabolicity of the
actual odd quotient of the open first Leray term. -/
theorem exists_surfaceCorrections_zero_on_markedOpen_of_parabolic
    (i : M ⟶ opTop (X₀ f (V := V))) (hi : Topology.IsOpenEmbedding i)
    (s : opTop (X₀ f (V := V)) ⟶ opTop (X₀ f (V := V))) (hs : Topology.IsOpenEmbedding s)
    (hs₀ : s ≫ f₀ f (V := V) = f₀ f (V := V))
    {I : Type} [Fintype I] (C : I → CompactSurfaceCover V)
    (u : ∀ i, (directImageConstant (C i).ν)⟦(-4 : ℤ)⟧ ⟶ K f)
    (hAff : IsIso ((firstStepToDegreeOne (opTop V) 4).app (directImageConstant (i ≫ f₀ f (V := V)))))
    (x : C5 X) (y : (H (opTop V) 5).obj (((t (opTop V)).truncLE 4).obj (K f)))
    (hY : lerayStepOne (f₀ f (V := V)) 5 y = ρ f (V := V) x)
    (hOdd : restrictCohomology s hs 5 (ρ f (V := V) x) = -(ρ f (V := V) x))
    (hParabolic :
      let a := sourceRestrictionImageQuotient i (f₀ f (V := V))
        (𝟙 _ - sourceOverEndomorphism (f₀ f (V := V)) s hs₀)
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f) y) ∈
        parabolicImage V.inclusion' _)
    (split :
      let a := sourceRestrictionImageQuotient i (f₀ f (V := V))
        (𝟙 _ - sourceOverEndomorphism (f₀ f (V := V)) s hs₀)
      ∃ σ : ∀ i, _ ⟶ (C i).coefficient,
        ∑ i, σ i ≫ coefficient f (C i) (u i) ≫ a = 𝟙 _) :
    ∃ z : ∀ i, (C i).cohomology,
      restrictCohomology i hi 5 ((ρ f (V := V) x) -
        ∑ i, oddCohomologyProjection s hs (compactSurfaceCoverAction f (C i) (u i) (z i))) = 0 := by
  let φ := f₀ f (V := V)
  let e := 𝟙 _ - sourceOverEndomorphism φ s hs₀
  let a := sourceRestrictionImageQuotient i φ e
  change ∃ σ : ∀ i, _ ⟶ (C i).coefficient, ∑ i, σ i ≫ coefficient f (C i) (u i) ≫ a = 𝟙 _ at split
  obtain ⟨σ,hσ⟩ := split
  obtain ⟨z,w,hw,hW⟩ := exists_finiteSurfaceCorrection_of_parabolic_quotient f C u a σ hσ y hParabolic
  rw [hY] at hw
  let d := ρ f (V := V) x - ∑ i, compactSurfaceCoverAction f (C i) (u i) (z i)
  let res := restrictCohomology i hi 5
  have hv := sourceRestriction_zero_of_firstLeray_image i φ hi e hAff w hW
  have hnorm := sourceOverEndomorphism_difference φ s hs₀ hs (firstStepInclusion (K f) 5 w)
  change (hypercohomology_pushforwardIso φ 5 (constantRationalComplex (opTop (X₀ f (V := V))))).hom
      ((H (opTop V) 5).map e (firstStepInclusion (K f) 5 w)) =
        lerayStepOne φ 5 w - restrictCohomology s hs 5 (lerayStepOne φ 5 w) at hnorm
  have hd : res (d - restrictCohomology s hs 5 d) = 0 := by
    rw [hw] at hnorm
    exact (congrArg (fun a => res a) hnorm).symm.trans hv
  let op := oddCohomologyProjection s hs
  have hC : res (op d) = 0 := by
    change res.hom ((2 : ℚ)⁻¹ • (d - restrictCohomology s hs 5 d)) = 0
    rw [map_smul,show res.hom (d - restrictCohomology s hs 5 d) = 0 from hd,smul_zero]
  change res.hom (op (ρ f (V := V) x - ∑ i,
    compactSurfaceCoverAction f (C i) (u i) (z i))) = 0 at hC
  rw [map_sub,map_sum,show op (ρ f (V := V) x) = _ from oddCohomologyProjection_eq_of_odd s hs _ hOdd] at hC
  exact ⟨z,hC⟩

#print axioms exists_surfaceCorrections_zero_on_markedOpen_of_parabolic

end
end MumfordUpstream.CurveMarkedSurfaceCorrections
