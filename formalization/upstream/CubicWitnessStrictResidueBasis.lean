import MumfordUpstream.CubicWitnessCenterZariskiResidue
import MumfordUpstream.SmoothSchemeResidueOffBoundary
import MumfordUpstream.AffineCrossingRefinement

/-! The same smooth compact strict transform has a basis of Zariski
residue charts at its points, including both exceptional fibres. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev μ := witnessModificationStructure h₀ h₁ hA hdet D hD

theorem witnessStrictZariskiResidue_at_complexPoint
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ (M h₀ h₁ hA hdet D hD).globalModel),
        IsOpenImmersion j ∧ (w ≫ J h₀ h₁ hA hdet D hD) (IsLocalRing.closedPoint ℂ) ∈ Set.range j ∧
        j ≫ μ h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
        (J h₀ h₁ hA hdet D hD).ker.comap j = (hypersurfaceInAmbient z.g).ker ∧
        (E h₀ h₁ hA hdet D hD).comap j = (hypersurfaceInAmbient z.t).ker ∧
        ∀ n, (z.logResidueShortComplex n).ShortExact := by
  let I := J h₀ h₁ hA hdet D hD
  let E₀ := E h₀ h₁ hA hdet D hD
  let m := M h₀ h₁ hA hdet D hD
  let x := w (IsLocalRing.closedPoint ℂ)
  let Y := Over.mk (μ h₀ h₁ hA hdet D hD)
  let : IsClosedImmersion I := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : Smooth Y.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth (I ≫ Y.hom) := hS
  by_cases hc : m.toBase (I x) ∈ witnessCompactPoints
  · exact witnessStrictZariskiResidue_at_center h₀ h₁ hA hdet D hD hForm w hw hc
  · have hx : I x ∉ E₀.support := by
      change I x ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support
      rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
      change m.toBase (I x) ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set _)
      rwa [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD]
    obtain ⟨V,hV,g,hg,hI⟩ := witnessStrictIdeal_locallyRegularPrincipal_off_centers h₀ h₁ hA hdet D hD (I x) hc
    obtain ⟨A,_,ι,_,_,z,j,hOpen,hPoint,hℂ,hG,hT,_,hSES⟩ :=
      exists_smoothZariskiResidue_offBoundary Y I E₀ x hx V hV g hg hI
    exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,j,hOpen,hPoint,hℂ,hG,hT,hSES⟩

theorem witnessStrictZariskiResidue_in_open
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))
    (W : (M h₀ h₁ hA hdet D hD).globalModel.Opens) (x : X h₀ h₁ hA hdet D hD)
    (hx : J h₀ h₁ hA hdet D hD x ∈ W) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ (M h₀ h₁ hA hdet D hD).globalModel),
        IsOpenImmersion j ∧ J h₀ h₁ hA hdet D hD x ∈ Set.range j ∧ Set.range j ⊆ W ∧
        j ≫ μ h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
        (J h₀ h₁ hA hdet D hD).ker.comap j = (hypersurfaceInAmbient z.g).ker ∧
        (E h₀ h₁ hA hdet D hD).comap j = (hypersurfaceInAmbient z.t).ker ∧
        ∀ n, (z.logResidueShortComplex n).ShortExact := by
  let X₀ := X h₀ h₁ hA hdet D hD
  let I := J h₀ h₁ hA hdet D hD
  let s := witnessStrictStructure h₀ h₁ hA hdet D hD
  let V : X₀.Opens := I ⁻¹ᵁ W
  let : JacobsonSpace X₀ := LocallyOfFiniteType.jacobsonSpace s
  let Charts := Σ A : CommRingCat.{0},
    Σ _ : Algebra ℂ A, Σ ι : Type, Σ _ : Fintype ι, Σ _ : LinearOrder ι,
    Σ z : AffineCrossingData A ι,
    {j : Spec A ⟶ (M h₀ h₁ hA hdet D hD).globalModel // IsOpenImmersion j ∧ Set.range j ⊆ W ∧
      j ≫ μ h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      I.ker.comap j = (hypersurfaceInAmbient z.g).ker ∧
      (E h₀ h₁ hA hdet D hD).comap j = (hypersurfaceInAmbient z.t).ker}
  let chartOpen (a : Charts) : (M h₀ h₁ hA hdet D hD).globalModel.Opens := by
    let : IsOpenImmersion a.2.2.2.2.2.2.1 := a.2.2.2.2.2.2.2.1
    exact a.2.2.2.2.2.2.1.opensRange
  let U := ⨆ a : Charts, chartOpen a
  have hxU : I x ∈ U := by
    by_contra hn
    let L : Set X₀ := (V : Set X₀) ∩ (I ⁻¹ᵁ U : Set X₀)ᶜ
    have hL : IsLocallyClosed L := V.2.isLocallyClosed.inter (I ⁻¹ᵁ U).2.isClosed_compl.isLocallyClosed
    obtain ⟨y,hy,hyClosed⟩ := nonempty_inter_closedPoints (Z := L) ⟨x,hx,hn⟩ hL
    let w := pointOfClosedPoint s y hyClosed
    have hw : w (IsLocalRing.closedPoint ℂ) = y := pointOfClosedPoint_apply s y hyClosed _
    obtain ⟨A,_,ι,_,_,z,j,hj,hJ,hℂ,hG,hT,_⟩ := witnessStrictZariskiResidue_at_complexPoint h₀ h₁ hA hdet D hD
      hForm hS w (pointOfClosedPoint_comp s y hyClosed)
    let : IsOpenImmersion j := hj
    have hyj : I y ∈ Set.range j := by
      change I (w (IsLocalRing.closedPoint ℂ)) ∈ Set.range j at hJ
      rwa [hw] at hJ
    obtain ⟨a,d,hyK,hKW,hKℂ,hKG,hKT,_⟩ :=
      exists_affineCrossing_refinement (μ h₀ h₁ hA hdet D hD) I.ker (E h₀ h₁ hA hdet D hD)
        z j hℂ hG hT (I y) hyj W hy.1
    let B := CommRingCat.of (Localization.Away a)
    let k := Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j
    let K : Charts := ⟨B,inferInstance,ι,inferInstance,inferInstance,d,⟨k,inferInstance,hKW,hKℂ,hKG,hKT⟩⟩
    have hMem : I y ∈ U := Opens.mem_iSup.mpr ⟨K,hyK⟩
    exact hy.2 hMem
  obtain ⟨⟨A,_,ι,_,_,z,j,hj,hsub,hℂ,hG,hT⟩,hxJ⟩ := Opens.mem_iSup.mp hxU
  exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,j,hj,hxJ,hsub,hℂ,hG,hT,z.logResidueShortComplex_shortExact⟩

#print axioms witnessStrictZariskiResidue_at_complexPoint
#print axioms witnessStrictZariskiResidue_in_open

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
