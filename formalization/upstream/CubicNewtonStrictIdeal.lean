import MumfordUpstream.CubicWitnessNewtonChartEquations
import MumfordUpstream.CubicWitnessStrictNewtonLocal
import MumfordUpstream.CubicWitnessReesStrictImage
import MumfordUpstream.AffineEtaleRegularPrincipal
import MumfordUpstream.AlgebraicAffineCartierSections
import Mumford.CubicToricBlowupProper
import Mumford.CubicNativeNewtonStrictLogChart

/-! The strict hypersurface on the whole Newton modification is the
scheme-theoretic closure of the actual inverse image off the centre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric
open CubicAlgebraicDivisorOverlap
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

private abbrev X := witnessNewtonScheme
private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev outside : X.Opens := witnessNewtonToAmbient ⁻¹ᵁ affineCenterComplement ampleMonomialIdeal
private abbrev c (F : MvPolynomial NewtonVariable ℂ) := hypersurfaceInAmbient (rename variableIndex F)
private abbrev T (F : MvPolynomial NewtonVariable ℂ) := pullback witnessNewtonToAmbient (c F)
private abbrev p (F : MvPolynomial NewtonVariable ℂ) : T F ⟶ X := pullback.fst _ _
private abbrev U (F : MvPolynomial NewtonVariable ℂ) : (T F).Opens := p F ⁻¹ᵁ outside
private abbrev parameter (F : MvPolynomial NewtonVariable ℂ) := (U F).ι ≫ p F

def newtonStrictIdeal (F : MvPolynomial NewtonVariable ℂ) : X.IdealSheafData := (parameter F).ker

private theorem localizedClosedPullback {A : CommRingCat.{0}} {X Z : Scheme.{0}}
    (w : Spec A ⟶ X) (d : Z ⟶ X) (V : X.Opens) (g t : A)
    (hV : w ⁻¹ᵁ V = PrimeSpectrum.basicOpen t)
    {l : Spec (.of (hypersurfaceRing g)) ⟶ Z}
    (h : IsPullback l (hypersurfaceInAmbient g) d w) :
    ∃ p : Spec (.of (hypersurfaceOpenRing g t)) ⟶ (d ⁻¹ᵁ V).toScheme,
      IsPullback p (hypersurfaceOpenInAmbient g t) ((d ⁻¹ᵁ V).ι ≫ d) w := by
  let A' := CommRingCat.of (hypersurfaceRing g)
  let w₀ := hypersurfaceInAmbient g
  let V' := d ⁻¹ᵁ V
  let t' : A' := Ideal.Quotient.mk _ t
  let O : (Spec A').Opens := PrimeSpectrum.basicOpen t'
  have hO : l ⁻¹ᵁ V' = O := by
    rw [← Scheme.Hom.comp_preimage,h.w,Scheme.Hom.comp_preimage,hV]
    exact SpecMap_preimage_basicOpen (CommRingCat.ofHom (Ideal.Quotient.mk _)) _
  let e := (basicOpenIsoSpecAway (R := A') t').symm ≪≫ ((Spec A').isoOfEq hO).symm
  let v := Spec.map (CommRingCat.ofHom (algebraMap A' (hypersurfaceOpenRing g t)))
  have he : e.hom ≫ (l ⁻¹ᵁ V').ι = v := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,Scheme.isoOfEq_inv_ι _ hO]
    have hb : (basicOpenIsoSpecAway (R := A') t').hom ≫ v = O.ι :=
      basicOpenIsoSpecAway_hom_SpecMap (R := A') t'
    rw [← hb,Iso.inv_hom_id_assoc]
  let u := e.hom ≫ (l ∣_ V')
  have h₁ : IsPullback u v V'.ι l := by
    refine (isPullback_morphismRestrict l V').of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · change (l ∣_ V') ≫ 𝟙 _ = e.inv ≫ e.hom ≫ (l ∣_ V')
      rw [Category.comp_id,Iso.inv_hom_id_assoc]
    · change (l ⁻¹ᵁ V').ι ≫ 𝟙 _ = e.inv ≫ v
      rw [Category.comp_id,← he,Iso.inv_hom_id_assoc]
    · simp
    · simp
  have hv : v ≫ w₀ = hypersurfaceOpenInAmbient g t := by
    dsimp only [v,w₀,hypersurfaceInAmbient,hypersurfaceOpenInAmbient,hypersurfaceOpenRingMap]
    rw [← Spec.map_comp]
    rfl
  exact ⟨u,hv ▸ h₁.paste_vert h⟩

theorem newtonStrictIdeal_comap_chart
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    let F := normalizedLocalPolynomial κ δ f + G
    (newtonStrictIdeal F).comap (witnessNewtonPolynomialChart a) =
      (hypersurfaceInAmbient (strictPolynomial a F)).ker := by
  intro F
  let w := witnessNewtonPolynomialChart a
  let g := witnessNewtonPolynomialPullback a F
  let t := chartExceptionalEquation a
  let f₀ := witnessNewtonToAmbient
  let J : Ideal NewtonAmbientRing := Ideal.span {rename variableIndex F}
  let : Algebra NewtonAmbientRing P := (chartToNewtonBaseRing a).toAlgebra
  have hm : J.map (algebraMap NewtonAmbientRing P) = Ideal.span {g} := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun x : P => Ideal.span {x}) (witnessNewtonPolynomialChart_pullback_equation a F)
  have hC : ∃ r : Spec (.of (hypersurfaceRing g)) ⟶ Spec (.of (hypersurfaceRing (rename variableIndex F))),
      IsPullback r (hypersurfaceInAmbient g) (c F) (w ≫ f₀) := by
    change ∃ r, IsPullback r (hypersurfaceInAmbient g) (c F) (witnessNewtonPolynomialChart a ≫ witnessNewtonToAmbient)
    rw [witnessNewtonPolynomialChart_toAmbient]
    have h' : ∃ r : Spec (.of (P ⧸ J.map (algebraMap NewtonAmbientRing P))) ⟶
        Spec (.of (NewtonAmbientRing ⧸ J)),
        IsPullback r (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map (algebraMap NewtonAmbientRing P)))))
          (c F) (Spec.map (CommRingCat.ofHom (chartToNewtonBaseRing a))) :=
      ⟨_,Affine.QuotientBaseChange.Construction.affineQuotient_baseChange_isPullback (S := P) J⟩
    rwa [hm] at h'
  obtain ⟨r,H⟩ := hC
  have hL := H.of_right' (IsPullback.of_hasPullback f₀ (c F)).flip
  have hw : w ⁻¹ᵁ outside = PrimeSpectrum.basicOpen t := by
    rw [← Scheme.Hom.comp_preimage]
    exact witnessNewtonPolynomialChart_outside a
  obtain ⟨u,Hu⟩ := localizedClosedPullback (A := CommRingCat.of P) w (p F) outside g t hw hL
  let : IsClosedImmersion (c F) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let : IsClosedImmersion (p F) := inferInstanceAs (IsClosedImmersion (pullback.fst f₀ (c F)))
  let : IsProper f₀ := witnessNewtonToAmbient_isProper
  let : IsLocallyNoetherian ambientNewtonSpace :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of NewtonAmbientRing)))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f₀
  let : IsLocallyNoetherian (T F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
  let : QuasiCompact (parameter F) := inferInstanceAs (QuasiCompact ((U F).ι ≫ p F))
  obtain ⟨s,Hs⟩ := schemeImage_openBaseChange _ _ _ _ Hu.flip
  have hK' : ((parameter F).ker.subschemeι.ker).comap w =
      (hypersurfaceOpenInAmbient g t).ker.subschemeι.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Hs.flip.isoPullback_inv_fst,
      Scheme.Hom.ker_comp_of_isIso]
  have hK : (newtonStrictIdeal F).comap w = (hypersurfaceOpenInAmbient g t).ker := by
    simpa only [newtonStrictIdeal,Scheme.IdealSheafData.ker_subschemeι] using hK'
  exact hK.trans (witnessNewtonPolynomialChart_strictKernel κ δ f hκ ht G hG a)

#print axioms newtonStrictIdeal_comap_chart

theorem newtonStrictIdeal_cartier
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let F := normalizedLocalPolynomial κ δ f + G
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (newtonStrictIdeal F).subschemeι := by
  intro F x
  obtain ⟨a,y,hy⟩ := polynomialNewtonChart_covers x
  let w := witnessNewtonPolynomialChart a
  let g := strictPolynomial a F
  let I := newtonStrictIdeal F
  have hg : IsRegular g := normalizedStrictEquation_isRegular κ δ f hκ ht G hG a
  obtain ⟨V,hV,s,hs,hK⟩ := affineDivisorSchemeInclusion_regularPrincipal P g hg y
  have hJ : (I.comap w).ideal V = Ideal.span {s} := by
    change RingHom.ker ((affineDivisorSchemeInclusion P g).app V.1).hom = Ideal.span {s} at hK
    rw [← Scheme.Hom.ker_apply] at hK
    change ((newtonStrictIdeal F).comap (witnessNewtonPolynomialChart a)).ideal V = _
    rw [newtonStrictIdeal_comap_chart κ δ f hκ ht G hG a]
    exact hK
  obtain ⟨W,hW,s',hs',hsI⟩ := regularPrincipalIdeal_transport_openImmersion I w V hV s hs hJ
  refine ⟨W,hy ▸ hW,s',hs',?_⟩
  rw [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι]
  exact hsI

#print axioms newtonStrictIdeal_cartier

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
