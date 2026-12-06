import MumfordUpstream.SmoothAffineCrossingDescent
import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicWitnessCertifiedCrossing
import MumfordUpstream.CubicWitnessCenterResidueCharts

/-! The actual compact strict and exceptional divisors admit Zariski
residue charts at each complex point over either centre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)

theorem witnessStrictZariskiResidue_at_center
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hc : ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase)
      (IsLocalRing.closedPoint ℂ) ∈ witnessCompactPoints) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ (M h₀ h₁ hA hdet D hD).globalModel),
      IsOpenImmersion j ∧ (w ≫ J h₀ h₁ hA hdet D hD) (IsLocalRing.closedPoint ℂ) ∈ Set.range j ∧
      j ≫ witnessModificationStructure h₀ h₁ hA hdet D hD = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      (J h₀ h₁ hA hdet D hD).ker.comap j = (hypersurfaceInAmbient z.g).ker ∧
      (E h₀ h₁ hA hdet D hD).comap j = (hypersurfaceInAmbient z.t).ker ∧
      ∀ n, (z.logResidueShortComplex n).ShortExact := by
  classical
  let ws := w ≫ J h₀ h₁ hA hdet D hD
  let w₀ := ws (IsLocalRing.closedPoint ℂ)
  obtain ⟨i,hi⟩ := hc
  have hi' : ws ≫ (M h₀ h₁ hA hdet D hD).toBase =
      Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 i))) ≫ witnessFiniteAffineEmbedding := by
    refine witnessCompactCenter_specPoint_eq i _ ?_ hi.symm
    rw [Category.assoc,Category.assoc]
    exact hw
  obtain ⟨κ,δ,f,G,hκ,ht,hG,heq⟩ := hForm i
  obtain ⟨S,_,y,n,c,p,hEt,hPoint,hpℂ,hpG,hpT⟩ :=
    witnessStrictAffineCrossing_at_center h₀ h₁ hA hdet D hD i κ δ f hκ ht G hG heq w hw hi'
  obtain ⟨x,hx⟩ := hPoint
  let I := (J h₀ h₁ hA hdet D hD).ker
  let E₀ := E h₀ h₁ hA hdet D hD
  let V₀ := Y h₀ h₁ hA hdet D hD
  let : Smooth V₀.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Etale p := hEt
  let : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
    inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : LinearOrder (BoundaryChartIndices y n) := linearOrderOfSTO WellOrderingRel
  have hxG : c.g ∈ x.asIdeal := by
    have hxI : p x ∈ I.support := by
      change p x ∈ ((J h₀ h₁ hA hdet D hD).ker.support : Set _)
      rw [hx, Scheme.Hom.support_ker]
      exact subset_closure ⟨w (IsLocalRing.closedPoint ℂ),rfl⟩
    have hP : x ∈ (I.comap p).support := by
      rwa [Scheme.IdealSheafData.support_comap]
    rw [hpG] at hP
    change x ∈ ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c.g})))).ker.support : Set (Spec S)) at hP
    rw [affineQuotientIdeal_support] at hP
    exact hP (Ideal.mem_span_singleton_self c.g)
  obtain ⟨V,hV,g,_,hg⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hForm (p x)
  obtain ⟨W,hW,t,_,hT⟩ := witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD (p x)
  obtain ⟨A,_,ι,_,_,z,j,hOpen,hj,hjℂ,hjG,hjT,hResidue⟩ :=
    exists_zariskiResidue_near_smoothPoint V₀ I E₀ p hpℂ c hpG hpT x hxG V W hV hW g t hg hT
  exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,j,hOpen,hx ▸ hj,hjℂ,hjG,hjT,hResidue⟩

#print axioms witnessStrictZariskiResidue_at_center

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
