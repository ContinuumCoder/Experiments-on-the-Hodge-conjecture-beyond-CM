import MumfordUpstream.CubicWitnessRelaxedTopComparison
import MumfordUpstream.CubicNewtonCentreReadout
import MumfordUpstream.AffineFlatModuleSections

/-! A linear numerator readout of the compact relaxed top term
vanishes at each marked point of the original cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AffineCoverDirectImageComparison
open MumfordUpstream.CartesianAffineRefinement MumfordUpstream.AffineFlatModuleCohomology
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsFunctor
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000

private theorem newtonCentreIdeal_in_originKernel :
    newtonCentreGlobalIdeal ≤ RingHom.ker witnessNewtonOriginPoint.appTop.hom := by
  intro x hx
  let E := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  let A := Scheme.ΓSpecIso (CommRingCat.of NewtonAmbientRing)
  let f := CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) x
  change constantCoeff (A.hom x) = 0 at hx
  change (witnessNewtonOriginPoint.appTop.hom) x = 0
  apply E.commRingCatIsoToRingEquiv.injective
  rw [map_zero]
  change E.hom ((Spec.map f).appTop x) = 0
  change E.hom ((Spec.map f).appTop x) = eval (0 : Fin 5 → ℂ) (A.hom x) at h
  rw [h,eval_zero,hx]

private theorem extendedCentreIdeal_in_pointKernel
    {U : Scheme.{0}} (g : U ⟶ ambientNewtonSpace) (q : Spec (.of ℂ) ⟶ U)
    (hq : q ≫ g = witnessNewtonOriginPoint) :
    newtonCentreGlobalIdeal.map g.appTop.hom ≤ RingHom.ker q.appTop.hom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have h := newtonCentreIdeal_in_originKernel hx
  change q.appTop (g.appTop x) = 0
  have h' : g.appTop ≫ q.appTop = witnessNewtonOriginPoint.appTop :=
    (Scheme.Hom.comp_appTop q g).symm.trans (congrArg Scheme.Hom.appTop hq)
  exact (ConcreteCategory.congr_hom h' x).trans h

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev π := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

include hForm in
/-- Any R-linear map evaluating the actual relaxed top term in the
original local coordinates has zero value at the marked point. -/
theorem witnessRelaxedDoublePole_readout_zero_at_centre (j₀ : Fin 2)
    (V : cubicAmbientScheme.Opens) (hV : IsAffineOpen V)
    (r : Spec (.of ℂ) ⟶ V.toScheme) (hr : r ≫ V.ι = witnessOriginalCentrePoint j₀) :
    let d := π h₀ h₁ hA hdet D hD
    let P := (coefficientGlobalSectionsFunctor (d ∣_ V).appTop.hom).obj
      ((L h₀ h₁ hA hdet D hD).restrict (d ⁻¹ᵁ V).ι)
    ∀ (f : P →ₗ[Γ(V.toScheme,⊤)] Γ(V.toScheme,⊤)) (z : P), r.appTop (f z) = 0 := by
  intro d P f z
  let M := L h₀ h₁ hA hdet D hD
  let N := doublePoleCoefficient
  obtain ⟨c,hEt,_,p,hp,hp'⟩ := witnessRelaxedDoubleTop_comparisonCharts h₀ h₁ hA hdet D hD hForm j₀
  let U := c.g ⁻¹ᵁ V
  let j := (c.ρ ⁻¹ᵁ U).ι
  let v := (d ⁻¹ᵁ V).ι
  let g₀ := c.g ∣_ V
  let g₁ := U.ι ≫ c.g'
  let ρ₀ := c.ρ ∣_ U
  let : cubicAmbientScheme.IsSeparated := ⟨by
    let : IsProper cubicAmbientToComplex :=
      (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
    rw [← terminal.comp_from cubicAmbientToComplex]
    infer_instance⟩
  let : (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.IsSeparated := ⟨by
    rw [← terminal.comp_from d]
    infer_instance⟩
  let : IsAffine c.T := c.affine
  let : IsAffine V.toScheme := hV
  let : IsAffine U.toScheme := affine_preimage_of_affine_source c.g V hV
  let : IsAffine ambientNewtonSpace := inferInstanceAs (IsAffine (Spec (CommRingCat.of NewtonAmbientRing)))
  let : Flat c.g := c.flat
  let : Flat g₀ := inferInstanceAs (Flat (c.g ∣_ V))
  let : Etale c.g' := hEt
  let : Etale g₁ := inferInstanceAs (Etale (U.ι ≫ c.g'))
  let : M.IsQuasicoherent := witnessRelaxedDoublePole_isQuasicoherent h₀ h₁ hA hdet D hD hForm
  let : QuasiCompact d := inferInstanceAs (QuasiCompact (π h₀ h₁ hA hdet D hD))
  let : CompactSpace (d ⁻¹ᵁ V).toScheme := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (d ⁻¹' (V : Set cubicAmbientScheme))
    exact QuasiCompact.isCompact_preimage (f := d) (V : Set cubicAmbientScheme) V.isOpen hV.isCompact
  let : ((d ⁻¹ᵁ V).toScheme).IsSeparated := ⟨by rw [← terminal.comp_from v]; infer_instance⟩
  obtain ⟨a₀,h₀',ha₀⟩ := exists_restrictCartesian c.leftSquare V
  have h₁' : IsPullback (j ≫ c.b) ρ₀ witnessNewtonToAmbient g₁ :=
    (isPullback_morphismRestrict c.ρ U).flip.paste_horiz c.rightSquare
  let K := Scheme.Modules.pullback a₀
  let J := Scheme.Modules.pullback j
  let e : K.obj (M.restrict v) ≅ (Scheme.Modules.pullback (j ≫ c.b)).obj N :=
    K.mapIso ((Scheme.Modules.restrictFunctorIsoPullback v).app M) ≪≫
    (Scheme.Modules.pullbackComp a₀ v).app M ≪≫ (Scheme.Modules.pullbackCongr ha₀).app M ≪≫
    (Scheme.Modules.pullbackComp j c.a).symm.app M ≪≫ J.mapIso c.coeff ≪≫
    (Scheme.Modules.pullbackComp j c.b).app N
  let A := Γ(V.toScheme,⊤)
  let B := Γ(U.toScheme,⊤)
  let R := Γ(ambientNewtonSpace,⊤)
  let Q := coefficientGlobalSectionsFunctor ρ₀.appTop.hom
  let : Algebra A B := g₀.appTop.hom.toAlgebra
  let : Algebra R B := g₁.appTop.hom.toAlgebra
  have hEt' : g₁.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) g₁ inferInstance
  let : Algebra.Etale R B := RingHom.etale_algebraMap.mp hEt'
  let eM : B ⊗[A] P ≃ₗ[B] newtonCentreGlobalIdeal.map (algebraMap R B) :=
    ((flatAffineModuleSectionsIso h₀' (M.restrict v) ≪≫ Q.mapIso e).toLinearEquiv).trans
      (newtonDoublePoleFlatIdealEquiv h₁')
  have hRange : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨p x,?_⟩,rfl⟩
    change c.g (p x) ∈ V
    rw [← Scheme.Hom.comp_apply, hp.trans hr.symm, Scheme.Hom.comp_apply]
    exact (r x).property
  let q := IsOpenImmersion.lift U.ι p hRange
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac U.ι p hRange
  have hq₀ : q ≫ g₀ = r := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,hq,hp,hr]
  have hq₁ : q ≫ g₁ = witnessNewtonOriginPoint := by
    rw [← Category.assoc, hq, hp']
  have h := readout_zero_of_newtonCentreIdeal eM q.appTop.hom (extendedCentreIdeal_in_pointKernel g₁ q hq₁) f z
  rw [← hq₀,Scheme.Hom.comp_appTop]
  exact h

#print axioms witnessRelaxedDoublePole_readout_zero_at_centre

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
