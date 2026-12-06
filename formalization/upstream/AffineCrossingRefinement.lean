import MumfordUpstream.AffineCrossingChartDescent

/-! Principal refinements of a residue chart preserve its equations and
its ordinary logarithmic residue sequence. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev quotientIdeal {R : CommRingCat.{0}} (g : R) : (Spec R).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker

theorem exists_affineCrossing_refinement
    {Y : Scheme.{0}} (μ : Y ⟶ Spec (.of ℂ)) (I E : Y.IdealSheafData)
    {A : CommRingCat.{0}} [Algebra ℂ A] {ι : Type} [Fintype ι] [LinearOrder ι]
    (c : AffineCrossingData A ι) (j : Spec A ⟶ Y) [IsOpenImmersion j]
    (hjℂ : j ≫ μ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hG : I.comap j = quotientIdeal c.g) (hT : E.comap j = quotientIdeal c.t)
    (x : Y) (hxj : x ∈ Set.range j) (W : Y.Opens) (hxW : x ∈ W) :
    ∃ (a : A) (d : AffineCrossingData (Localization.Away a) ι),
      let k := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ j
      x ∈ Set.range k ∧ Set.range k ⊆ W ∧
      k ≫ μ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away a))) ∧
      I.comap k = quotientIdeal d.g ∧ E.comap k = quotientIdeal d.t ∧
      ∀ n, (d.logResidueShortComplex n).ShortExact := by
  obtain ⟨z,hz⟩ := hxj
  have hz' : z ∈ j ⁻¹ᵁ W := by
    change j z ∈ W
    rwa [hz]
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,ha,hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz' (j ⁻¹ᵁ W).2
  let T := Localization.Away a
  let : Algebra.Etale A T := Algebra.Etale.of_isLocalizationAway a
  let d := c.etaleBaseChange (B := T)
  let v := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let k := v ≫ j
  have hr : Set.range v = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range T a
  have hxk : x ∈ Set.range k := by
    rw [← hr] at ha
    obtain ⟨w,hw⟩ := ha
    exact ⟨w,(congrArg j hw).trans hz⟩
  have hkW : Set.range k ⊆ W := by
    rintro _ ⟨w,rfl⟩
    exact hsub (hr ▸ Set.mem_range_self w)
  have hkℂ : k ≫ μ = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    dsimp only [k,v]
    rw [Category.assoc,hjℂ,← Spec.map_comp]
    congr 1
  have hK (L : Y.IdealSheafData) (g : A) (hL : L.comap j = quotientIdeal g) :
      L.comap k = quotientIdeal (algebraMap A T g) := by
    rw [Scheme.IdealSheafData.comap_comp,hL]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap A T))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap,Ideal.map_span,Set.image_singleton]
  exact ⟨a,d,hxk,hkW,hkℂ,hK _ _ hG,hK _ _ hT,d.logResidueShortComplex_shortExact⟩

#print axioms exists_affineCrossing_refinement

end
end MumfordUpstream
