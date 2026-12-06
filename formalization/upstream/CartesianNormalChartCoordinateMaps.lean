import MumfordUpstream.AnalyticClosedChartOpen
import MumfordUpstream.NormalChartOpenDiffeomorphRestriction
import MumfordUpstream.AnalyticChartHolomorphicPullback

/-! In a Cartesian chart of a smooth divisor, the actual coordinate
maps for the ambient and divisor restrict to the horizontal embedding. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  (A : Opens (schemeComplexPoints Z)) (T : Opens (N × ℂ))

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
private abbrev p := @schemeComplexPoints.map
private abbrev B' (B : Opens (schemeComplexPoints Z)) := (openImageFunctor f).obj B
private abbrev C' (B : Opens (schemeComplexPoints Z)) := preimageOpen i (B' f B)

variable (e : Diffeomorph 𝓘(ℂ,E Z) 𝓘(ℂ,N × ℂ) A T ∞)
  (d : Diffeomorph 𝓘(ℂ,E D) 𝓘(ℂ,N) (preimageOpen k A) (normalZeroOpen T) ∞)
  (hN : ∀ z : preimageOpen k A, (e ⟨p k z.val,z.property⟩).val = ((d z).val,0))
  (B : Opens (schemeComplexPoints Z))

private abbrev V := openDiffeomorphImage e B
private abbrev W := openDiffeomorphImage d (preimageOpen k B)

include hN in
theorem normalSubset_horizontal :
    (W k A T d B : Set N) ⊆ (fun x : N => (x,(0 : ℂ))) ⁻¹' (V A T e B : Set (N × ℂ)) := by
  have hEq := normalZeroOpen_openDiffeomorphImage (p k) (schemeComplexPoints.continuous_map k)
    A T e d hN B
  intro y hy
  have h' : y ∈ normalZeroOpen (V A T e B) := hEq.symm ▸ hy
  exact h'

/-- The actual ambient parameterization, into the image of the affine chart. -/
def cartesianNormalAmbientMap : V A T e B → B' f B :=
  fun z =>
    let t := openDiffeomorphInverse e B z
    ⟨p f t.val,⟨t.val,t.property,rfl⟩⟩

theorem cartesianNormalAmbientMap_smooth :
    ContMDiff 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E Y) ∞ (cartesianNormalAmbientMap f A T e B) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contMDiff_nativeScheme_map f ∞).comp
    ((show ContMDiff 𝓘(ℂ,E Z) 𝓘(ℂ,E Z) ∞ (Subtype.val : B → schemeComplexPoints Z)
      from contMDiff_subtype_val).comp (openDiffeomorphInverse_smooth e B))

/-- The actual closed parameterization on the same Cartesian chart. -/
def cartesianNormalDivisorMap : W k A T d B → C' f i B :=
  fun z => analyticCartesianOpenMap k w f i h B (openDiffeomorphInverse d (preimageOpen k B) z)

theorem cartesianNormalDivisorMap_smooth :
    ContMDiff 𝓘(ℂ,N) 𝓘(ℂ,E X) ∞ (cartesianNormalDivisorMap k w f i h A T d B) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contMDiff_nativeScheme_map w ∞).comp
    ((show ContMDiff 𝓘(ℂ,E D) 𝓘(ℂ,E D) ∞ (Subtype.val : preimageOpen k B → schemeComplexPoints D)
      from contMDiff_subtype_val).comp (openDiffeomorphInverse_smooth d (preimageOpen k B)))

include hN in
def cartesianNormalHorizontalMap : W k A T d B → V A T e B :=
  coordinateOpenMap (ContinuousLinearMap.inl ℂ N ℂ) (W k A T d B) (V A T e B)
    (normalSubset_horizontal k A T e d hN B)

include hN in
theorem cartesianNormalCoordinateMaps_comm (x : W k A T d B) :
    p i (cartesianNormalDivisorMap k w f i h A T d B x).val =
      (cartesianNormalAmbientMap f A T e B (cartesianNormalHorizontalMap k A T e d hN B x)).val := by
  let a := openDiffeomorphInverse d (preimageOpen k B) x
  let b := openDiffeomorphInverse e B (cartesianNormalHorizontalMap k A T e d hN B x)
  have hA : a.val ∈ preimageOpen k A := by
    change (p k (d.symm _).val) ∈ A
    exact (d.symm _).property
  let a₀ : preimageOpen k A := ⟨a.val,hA⟩
  let v := cartesianNormalHorizontalMap k A T e d hN B x
  let t : T := ⟨v.val,openDiffeomorphImage_le e B v.property⟩
  have hb : e ⟨p k a.val,hA⟩ = t := by
    apply Subtype.ext
    have h₀ := hN a₀
    have h₁ : (d a₀).val = x.val := congrArg Subtype.val (d.apply_symm_apply _)
    exact h₀.trans (congrArg (fun z => (z,(0 : ℂ))) h₁)
  have h₁ : p k a.val = b.val := by
    have hc := congrArg (fun z => (e.symm z).val) hb
    exact (congrArg Subtype.val (e.symm_apply_apply ⟨p k a.val,hA⟩)).symm.trans hc
  have hp : k ≫ f = w ≫ i := Over.OverMorphism.ext h.w
  exact (congrArg (fun j : D ⟶ Y => p j a.val) hp).symm.trans (congrArg (p f) h₁)

#print axioms cartesianNormalCoordinateMaps_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
