import MumfordUpstream.AlgebraicZariskiCrossingIdealResidue
import MumfordUpstream.AffineRegularPrincipalDescent
import MumfordUpstream.AffineEtaleOverlap

/-! Descent of affine residue charts through an arbitrary open immersion
into the same complex scheme. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open Mumford.Cubic AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev quotientSchemeIdeal {A : CommRingCat.{0}} (g : A) : (Spec A).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker

private theorem quotientSchemeIdeal_comap {A B : CommRingCat.{0}} (f : A ⟶ B) (g : A) :
    (quotientSchemeIdeal g).comap (Spec.map f) = quotientSchemeIdeal (f.hom g) := by
  let : Algebra A B := f.hom.toAlgebra
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
  rfl

theorem exists_zariskiResidue_on_affineOpen
    {Y : Scheme.{0}} (σ : Y ⟶ Spec (.of ℂ)) (I E : Y.IdealSheafData)
    {A S : CommRingCat.{0}} [Algebra ℂ A] [Algebra ℂ S]
    (j : Spec A ⟶ Y) [IsOpenImmersion j] (p : Spec S ⟶ Y) [Etale p]
    (hjℂ : j ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hpℂ : p ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap ℂ S)))
    {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (b : Basis ι A Ω[A⁄ℂ]) (c : AffineCrossingData S κ) (g t : A)
    (hjG : I.comap j = quotientSchemeIdeal g) (hjT : E.comap j = quotientSchemeIdeal t)
    (hpG : I.comap p = quotientSchemeIdeal c.g) (hpT : E.comap p = quotientSchemeIdeal c.t)
    (x : Spec S) (hx : p x ∈ Set.range j) (hxG : c.g ∈ x.asIdeal) :
    ∃ (a : A) (z : AffineCrossingData (Localization.Away a) ι),
      let l := CommRingCat.ofHom (algebraMap A (Localization.Away a))
      p x ∈ Set.range (Spec.map l ≫ j) ∧
      I.comap (Spec.map l ≫ j) = quotientSchemeIdeal z.g ∧
      E.comap (Spec.map l ≫ j) = quotientSchemeIdeal z.t ∧
      ∀ n, (z.logResidueShortComplex n).ShortExact := by
  obtain ⟨T,e,u,v,_,hxe,hu,hv,heU,heV⟩ := exists_affine_etale_overlap p (𝟙 (Spec S)) j (𝟙 (Spec S))
    hx (Set.mem_range_self x)
  have he : e = Spec.map v := by simpa only [Category.comp_id] using heV
  have hEq : Spec.map u ≫ j = Spec.map v ≫ p := heU.symm.trans (congrArg (· ≫ p) he)
  let aA := CommRingCat.ofHom (algebraMap ℂ A)
  let aS := CommRingCat.ofHom (algebraMap ℂ S)
  have huv : aA ≫ u = aS ≫ v := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    change Spec.map u ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map v ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S))
    rw [← hjℂ,← hpℂ,← Category.assoc,← Category.assoc,hEq]
  let : Algebra A T := u.hom.toAlgebra
  let : Algebra S T := v.hom.toAlgebra
  let : Algebra ℂ T := (v.hom.comp (algebraMap ℂ S)).toAlgebra
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ A T := IsScalarTower.of_algebraMap_eq (fun r =>
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom huv) r).symm)
  let : Algebra.Etale A T := ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := u)).mp hu).toAlgebra
  let : Algebra.Etale S T := ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := v)).mp hv).toAlgebra
  let : Module.Flat A T := inferInstance
  let d := c.etaleBaseChange (B := T)
  have hIdeal (L : Y.IdealSheafData) (a : A) (s : S)
      (ha : L.comap j = quotientSchemeIdeal a) (hs : L.comap p = quotientSchemeIdeal s) :
      Ideal.span ({v.hom s} : Set T) = Ideal.span {u.hom a} := by
    have h := congrArg L.comap hEq.symm
    rw [Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp,hs,ha,
      quotientSchemeIdeal_comap,quotientSchemeIdeal_comap] at h
    exact affineQuotientIdeal_injective h
  obtain ⟨q,hq⟩ := hxe
  have hq' : Spec.map v q = x := he ▸ hq
  have hqG : d.g ∈ q.asIdeal := by
    change c.g ∈ (Spec.map v q).asIdeal
    rwa [hq']
  obtain ⟨a,ha,z,hzG,hzT,hz⟩ := AffineCrossingData.exists_zariskiResidue_of_etaleCrossingIdeals
    b d g t (hIdeal I g c.g hjG hpG) (hIdeal E t c.t hjT hpT) q hqG
  let l := CommRingCat.ofHom (algebraMap A (Localization.Away a))
  change Spec.map u q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) at ha
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a) a] at ha
  obtain ⟨r,hr⟩ := ha
  refine ⟨a,z,⟨r,?_⟩,?_,?_,hz⟩
  · change j (Spec.map l r) = p x
    rw [show Spec.map l r = Spec.map u q from hr,← Scheme.Hom.comp_apply,hEq,Scheme.Hom.comp_apply,hq']
  · rw [Scheme.IdealSheafData.comap_comp,hjG,quotientSchemeIdeal_comap, hzG]
    rfl
  · rw [Scheme.IdealSheafData.comap_comp,hjT,quotientSchemeIdeal_comap, hzT]
    rfl

#print axioms exists_zariskiResidue_on_affineOpen

end
end MumfordUpstream
