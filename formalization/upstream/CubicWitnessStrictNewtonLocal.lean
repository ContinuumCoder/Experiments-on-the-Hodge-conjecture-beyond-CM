import MumfordUpstream.CubicWitnessStrictChartComparison
import MumfordUpstream.AffineEtaleOverlap
import OAI.AlgebraicGeometry.Resolution.Blowups.GeneratedBlowupCover

/-! Around every point of the pointed étale comparison, the compact
strict transform is the pullback of the principal Newton strict divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessAffineCenterUnion h₀ h₁ hA hdet D
private abbrev P := MvPolynomial (Fin 5) ℂ

private theorem compactReesChart_covers_local (w : (M h₀ h₁ hA hdet D hD).localModel) :
    ∃ i : J h₀ h₁ hA hdet D, w ∈ Set.range (witnessReesLocalChart h₀ h₁ hA hdet D hD i) := by
  let I := J h₀ h₁ hA hdet D
  have hI : Ideal.span (Set.range (fun x : I => (x : NewtonAmbientRing))) = I := by
    rw [show Set.range (fun x : I => (x : NewtonAmbientRing)) = (I : Set NewtonAmbientRing) from
      Subtype.range_coe]
    exact le_antisymm (Ideal.span_le.mpr (fun _ h => h)) Ideal.subset_span
  let C := GeneratedBlowupCover.Construction.affineBlowupGeneratorAffineCover I (fun x : I => x) hI
  refine ⟨C.cover.idx w, ?_⟩
  exact C.cover.covers w

theorem polynomialNewtonChart_covers (w : witnessNewtonScheme) :
    ∃ k : Fin 29, w ∈ Set.range (witnessNewtonPolynomialChart k) := by
  obtain ⟨k, x, h⟩ := witnessNewton_maximal_surjective w
  let E := Scheme.Spec.mapIso (actualNewtonChartPolynomialEquiv k).toCommRingCatIso.op
  refine ⟨k, E.inv x, ?_⟩
  change ((E.inv ≫ (E.hom ≫ witnessNewtonFaceOpen (maximalFace k))) x) = w
  rw [Iso.inv_hom_id_assoc]
  exact h

/-- The comparison is available around each point, with étale maps
from the affine neighbourhood to the compact and Newton models. -/
theorem witnessStrictNewtonLocal
    (j : Fin 2) (d : NewtonAmbientRing) {Y : Scheme.{0}}
    (π : Y ⟶ Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)))
    (a : Y ⟶ (M h₀ h₁ hA hdet D hD).globalModel) (b : Y ⟶ witnessNewtonScheme)
    [Etale a] [Etale b]
    (hIdeal : (J h₀ h₁ hA hdet D).map (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d) =
      ampleMonomialIdeal.map (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d))
    (ha : a ≫ (M h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫
        witnessFiniteAffineEmbedding))
    (hb : b ≫ witnessNewtonToAmbient =
      π ≫ Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)))
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Y) :
    ∃ (k : Fin 29) (S : CommRingCat.{0}) (e : Spec S ⟶ Y) (v : CommRingCat.of P ⟶ S),
      IsOpenImmersion e ∧ w ∈ Set.range e ∧ Etale (Spec.map v) ∧
        e ≫ b = Spec.map v ≫ witnessNewtonPolynomialChart k ∧
        (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap (e ≫ a) =
          (hypersurfaceInAmbient (strictPolynomial k (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j))).ker.comap
            (Spec.map v) := by
  let m := M h₀ h₁ hA hdet D hD
  let g : Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)) ⟶ Spec (.of NewtonAmbientRing) :=
    Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d))
  have hh : a ≫ m.toBase = (π ≫ g) ≫ m.baseInclusion := by
    change a ≫ m.toBase = (π ≫ g) ≫ witnessFiniteAffineEmbedding
    rw [Category.assoc]
    exact ha
  let a' := m.local_isPullback.lift a (π ≫ g) hh
  have hA' : a' ≫ m.localInclusion = a := m.local_isPullback.lift_fst _ _ _
  obtain ⟨i, y, hy⟩ := compactReesChart_covers_local h₀ h₁ hA hdet D hD (a' w)
  obtain ⟨k, hK⟩ := polynomialNewtonChart_covers (b w)
  let i₀ := witnessReesCompactChart h₀ h₁ hA hdet D hD i
  let j₁ := witnessNewtonPolynomialChart k
  let : IsOpenImmersion i₀ :=
    inferInstanceAs (IsOpenImmersion (witnessReesLocalChart h₀ h₁ hA hdet D hD i ≫ m.localInclusion))
  have hI : a w ∈ Set.range i₀ := by
    refine ⟨y, ?_⟩
    change m.localInclusion (witnessReesLocalChart h₀ h₁ hA hdet D hD i y) = a w
    rw [hy, ← Scheme.Hom.comp_apply, hA']
  obtain ⟨S, e, u, v, hE, hw, hEtU, hEtV, hEu, hEv⟩ :=
    exists_affine_etale_overlap a b i₀ j₁ hI hK
  let : Etale (Spec.map u) := hEtU
  let : Etale (Spec.map v) := hEtV
  have hu : (Spec.map u ≫ i₀) ≫ m.toBase =
      (e ≫ π) ≫ (g ≫ witnessFiniteAffineEmbedding) := by
    rw [← hEu, Category.assoc, ha, Category.assoc]
  have hv : (Spec.map v ≫ j₁) ≫ witnessNewtonToAmbient =
      (e ≫ π) ≫ Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)) := by
    rw [← hEv, Category.assoc, hb, Category.assoc]
  refine ⟨k, S, e, v, hE, hw, hEtV, hEv, ?_⟩
  rw [hEu, witnessStrictChartComparison h₀ h₁ hA hdet D hD i k j d u v (e ≫ π) hIdeal hu hv]
  let F := witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j
  change (hypersurfaceOpenInAmbient (witnessNewtonPolynomialPullback k F) (chartExceptionalEquation k)).ker.comap
    (Spec.map v) = (hypersurfaceInAmbient (strictPolynomial k F)).ker.comap (Spec.map v)
  rw [show F = normalizedLocalPolynomial κ δ f + G from hForm]
  rw [witnessNewtonPolynomialChart_strictKernel κ δ f hκ ht G hG k]

#print axioms witnessStrictNewtonLocal

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
