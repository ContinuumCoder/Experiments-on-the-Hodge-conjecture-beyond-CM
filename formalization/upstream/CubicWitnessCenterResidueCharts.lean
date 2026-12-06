import MumfordUpstream.CubicWitnessStrictCenterSmooth
import MumfordUpstream.CubicWitnessCommonLogIdealChart
import MumfordUpstream.CubicNewtonPointEvaluation
import MumfordUpstream.CubicWitnessNewtonCrossingPullback

/-! At each complex point of the compact strict divisor over a centre,
the actual reduced boundary and strict divisor admit one affine étale
crossing chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

private theorem affineHypersurface_comap {A B : CommRingCat.{0}} (f : A ⟶ B) (g : A) :
    (hypersurfaceInAmbient g).ker.comap (Spec.map f) = (hypersurfaceInAmbient (f.hom g)).ker := by
  let : Algebra A B := f.hom.toAlgebra
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
  rfl

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev W := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev μ := (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex
private abbrev ν := Spec.map (CommRingCat.ofHom (algebraMap ℂ ChartPolynomials))

theorem witnessStrictAffineCrossing_at_center
    (j : Fin 2) (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Spec (.of ℂ) ⟶ W h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hc : (w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase =
      Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessFiniteAffineEmbedding) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (y : Fin 5 → ℂ) (n : ℕ)
      (c : AffineCrossingData A (BoundaryChartIndices y n))
      (p : Spec A ⟶ (M h₀ h₁ hA hdet D hD).globalModel),
      Etale p ∧ (w ≫ J h₀ h₁ hA hdet D hD) (IsLocalRing.closedPoint ℂ) ∈ Set.range p ∧
      p ≫ μ h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      (J h₀ h₁ hA hdet D hD).ker.comap p = (hypersurfaceInAmbient c.g).ker ∧
      (E h₀ h₁ hA hdet D hD).comap p = (hypersurfaceInAmbient c.t).ker := by
  obtain ⟨d,a,b,ha,hb,hf,hg,hI,π,hp₀,hp₁⟩ :=
    witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let vN : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let vG : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let qBase := ReesGrading.Construction.affineBlowupToSpec (ampleMonomialIdeal.map vN)
  let gMap : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom vG
  let : Etale (Spec.map gMap) := hg
  have hG' : Etale (Spec.map gMap ≫ witnessFiniteAffineEmbedding) := inferInstance
  let : Etale a := MorphismProperty.of_isPullback ha.flip hG'
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  have hE : (E h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b :=
    commonNewton_reducedBoundary_comap_eq h₀ h₁ hA hdet D hD (B := B) vN vG
      (by exact hI) qBase a b (by exact hf) (by exact hg) (by exact ha) (by exact hb)
  obtain ⟨q,hq,_,hOrigin⟩ := witnessCommonNewton_liftComplexFibre h₀ h₁ hA hdet D hD j d
    a b _ ha hb.w π hp₀ hp₁ _ hc
  obtain ⟨k,S,e,v,hOpen,hMember,hV,hve,hStrict,hExceptional,_,r,_,hPullback,_⟩ :=
    witnessStrictNewtonLocal_logIdeals h₀ h₁ hA hdet D hD j d _ a b hI ha.w hb.w hE
      κ δ f hκ ht G hG hForm (q (IsLocalRing.closedPoint ℂ))
  let : IsOpenImmersion e := hOpen
  let : Etale (Spec.map v) := hV
  have hRange : Set.range q ⊆ Set.range e := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hMember
  let z := IsOpenImmersion.lift e q hRange
  have hz : z ≫ e = q := IsOpenImmersion.lift_fac e q hRange
  let σ := Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
  have hBase : a ≫ μ h₀ h₁ hA hdet D hD = b ≫ witnessNewtonToAmbient ≫ σ := by
    change a ≫ (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex = _
    rw [← Category.assoc a, ha.w, Category.assoc, Category.assoc, witnessCommonBaseStructure_eq h₀ h₁ hA hdet D j d]
    simpa only [Category.assoc] using congrArg (· ≫ σ) hb.w.symm
  have hS : (e ≫ a) ≫ μ h₀ h₁ hA hdet D hD = Spec.map v ≫ ν := by
    calc
      (e ≫ a) ≫ μ h₀ h₁ hA hdet D hD = e ≫ (a ≫ μ h₀ h₁ hA hdet D hD) := Category.assoc _ _ _
      _ = e ≫ (b ≫ witnessNewtonToAmbient ≫ σ) := congrArg (e ≫ ·) hBase
      _ = (Spec.map v ≫ witnessNewtonPolynomialChart k) ≫ witnessNewtonToAmbient ≫ σ := by
        rw [← Category.assoc e b, hve]
      _ = Spec.map v ≫ ((witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient) ≫ σ) := by
        simp only [Category.assoc]
      _ = _ := by rw [witnessNewtonPolynomialChart_structure]
  have hW : z ≫ (e ≫ a) = w ≫ J h₀ h₁ hA hdet D hD := by rw [← Category.assoc, hz, hq]
  have hℂ : z ≫ Spec.map v ≫ ν = 𝟙 _ := by
    rw [← hS, ← Category.assoc z, hW, Category.assoc]
    exact hw
  have hZ : z ≫ Spec.map v ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))) := by
    rw [← Category.assoc (Spec.map v), ← hve, ← Category.assoc z, ← Category.assoc z, hz]
    exact hOrigin
  obtain ⟨η,y,hη,hEval,hy⟩ := exists_evaluation_origin_of_nativePoint k v z hℂ hZ
  let P := strictPolynomial k (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)
  let s := hPullback.lift z w hW
  have hηg : η (v.hom P) = 0 := eval_eq_zero_of_hypersurfacePoint _ η s
    ((hPullback.lift_fst z w hW).trans hη)
  have hyP : eval y P = 0 := (DFunLike.congr_fun hEval P).symm.trans hηg
  have hyCoords : EtaleBoundaryCoordinates y P := by
    have hT : ∃ i : Fin 5, y i ≠ 0 ∧ eval y (pderiv i P) ≠ 0 := by
      dsimp only [P]
      rw [hForm]
      exact strictPolynomial_transverse_over_origin κ δ f hκ ht G hG k y hy (by simpa only [P,hForm] using hyP)
    obtain ⟨i,hi,hP⟩ := hT
    exact etaleBoundaryCoordinates_of_transverse y P i hi hP
  obtain ⟨U,u,_,n,c,hU,hPoint,hcG,hcT,hUℂ⟩ := exists_affineCrossingPullback_at_newtonPoint k P y hyCoords v η hEval
  let : IsOpenImmersion (Spec.map u) := hU
  let p := Spec.map u ≫ e ≫ a
  have hpContains : (w ≫ J h₀ h₁ hA hdet D hD) (IsLocalRing.closedPoint ℂ) ∈ Set.range p := by
    rw [← hη] at hPoint
    obtain ⟨x,hx⟩ := hPoint
    exact ⟨x, ((congrArg (e ≫ a) hx).trans (congrArg
      (fun α : Spec (.of ℂ) ⟶ (M h₀ h₁ hA hdet D hD).globalModel => α (IsLocalRing.closedPoint ℂ)) hW))⟩
  have hpℂ : p ≫ μ h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ U)) := by
    dsimp only [p]
    rw [Category.assoc, hS, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hUℂ
  have hpG : (J h₀ h₁ hA hdet D hD).ker.comap p = (hypersurfaceInAmbient c.g).ker := by
    dsimp only [p]
    rw [Scheme.IdealSheafData.comap_comp, hStrict, affineHypersurface_comap, hcG]
  have hpT : (E h₀ h₁ hA hdet D hD).comap p = (hypersurfaceInAmbient c.t).ker := by
    dsimp only [p]
    rw [Scheme.IdealSheafData.comap_comp, hExceptional, affineHypersurface_comap, hcT]
  exact ⟨U,inferInstance,y,n,c,p,inferInstance,hpContains,hpℂ,hpG,hpT⟩

#print axioms witnessStrictAffineCrossing_at_center

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
