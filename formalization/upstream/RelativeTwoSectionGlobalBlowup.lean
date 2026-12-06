import MumfordUpstream.RelativeTwoSectionBlowup
import MumfordUpstream.OpenModificationComparison
import MumfordUpstream.GlobalBlowupAffineChartComparison
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedGlobalCenter

/-! The modification at two finite-order sections is the blowup of their thickening in the whole scheme. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MumfordUpstream
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.Data.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {R B : Type} [CommRing R] [CommRing B] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
  (a : Spec (.of R) ⟶ X) [IsOpenImmersion a] (p : X ⟶ Spec (.of B)) [IsSeparated p]
  (ev : Fin 2 → R →+* B) (hEv : ∀ j, Function.Surjective (ev j))
  (hSec : ∀ j, Spec.map (CommRingCat.ofHom (ev j)) ≫ a ≫ p = 𝟙 _)
  (I : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0)
  (hI : ∀ j, (RingHom.ker (ev j)) ^ n ≤ I j ∧ I j ≤ RingHom.ker (ev j))

private abbrev M := relativeTwoSectionModification a p ev hEv hSec I n hn hI
private def c : Spec (.of (R ⧸ (I 0 ⊓ I 1))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I 0 ⊓ I 1)))
private abbrev J := (c I ≫ a).ker

include hEv hSec hn hI in
private theorem center_range : Set.range (c I ≫ a) = ((M a p ev hEv hSec I n hn hI).outside : Set X)ᶜ := by
  change Set.range (c I ≫ a) = (Set.range (Spec.map (CommRingCat.ofHom (ev 0)) ≫ a) ∪
    Set.range (Spec.map (CommRingCat.ofHom (ev 1)) ≫ a))ᶜᶜ
  rw [compl_compl]
  change Set.range (a ∘ c I) = _
  have hAff : Set.range (c I) = Set.range (Spec.map (CommRingCat.ofHom (ev 0))) ∪
        Set.range (Spec.map (CommRingCat.ofHom (ev 1))) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I 0 ⊓ I 1))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact affineCenter_support_is_sections ev hEv I n hn hI
  rw [Set.range_comp,hAff,Set.image_union,← Set.range_comp,← Set.range_comp]
  rfl

include hEv hSec hn hI in
private theorem center_isClosedImmersion : IsClosedImmersion (c I ≫ a) := by
  let : IsClosedImmersion (c I) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let V := (M a p ev hEv hSec I n hn hI).outside
  have hC : Set.range (c I ≫ a) = (V : Set X)ᶜ := center_range a p ev hEv hSec I n hn hI
  have hA : Set.range (c I ≫ a) ⊆ Set.range a := by
    rintro _ ⟨x,rfl⟩
    exact ⟨c I x,rfl⟩
  exact SupportedGlobalCenter.Construction.supported_center_composite_isClosedImmersion
    (c I) a (V : Set X)ᶜ V.isOpen.isClosed_compl hC.le
    (hC.ge.trans hA)

include hEv hSec hn hI in
private theorem center_support : ((J a I).support : Set X) = ((M a p ev hEv hSec I n hn hI).outside : Set X)ᶜ := by
  let : IsClosedImmersion (c I ≫ a) := center_isClosedImmersion a p ev hEv hSec I n hn hI
  change (((c I ≫ a).ker).support : Set X) = _
  rw [Scheme.Hom.support_ker,(c I ≫ a).isClosedEmbedding.isClosed_range.closure_eq]
  exact center_range a p ev hEv hSec I n hn hI

include hEv hSec hn hI in
theorem relativeTwoSectionModification_is_globalBlowup
    (hOut : ((M a p ev hEv hSec I n hn hI).outside : Set X).Nonempty) :
    ∃ hJ : J a I ≠ ⊥, ∃ e : (M a p ev hEv hSec I n hn hI).globalModel ≅ globalBlowup (J a I) hJ,
      e.hom ≫ globalBlowupToBase (J a I) hJ = (M a p ev hEv hSec I n hn hI).toBase := by
  let W := M a p ev hEv hSec I n hn hI
  let K := J a I
  have hSupp := center_support a p ev hEv hSec I n hn hI
  have hK : K ≠ ⊥ := by
    intro h
    change (K.support : Set X) = (W.outside : Set X)ᶜ at hSupp
    rw [h,Scheme.IdealSheafData.support_bot] at hSupp
    obtain ⟨x,hx⟩ := hOut
    have hX : x ∈ ((⊤ : TopologicalSpace.Closeds X) : Set X) := trivial
    rw [hSupp] at hX
    exact hX hx
  refine ⟨hK,?_⟩
  let : IsClosedImmersion (c I ≫ a) := center_isClosedImmersion a p ev hEv hSec I n hn hI
  have hC : K.comap a = (c I).ker := by
    have H : IsPullback (c I) (𝟙 _) a (c I ≫ a) := by
      simpa using (IsPullback.of_id_snd (f := c I)).paste_horiz (IsKernelPair.id_of_mono a)
    have h := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (c I ≫ a) a
    rw [← H.isoPullback_inv_fst,Scheme.Hom.ker_comp_of_isIso] at h
    exact h.symm
  let g := globalBlowupToBase K hK
  obtain ⟨l,hl⟩ := globalBlowup_specChart_of_comap_ker a K hK (I 0 ⊓ I 1) hC
  have hU : W.outside = K.support.compl := by
    ext x
    change x ∈ W.outside ↔ x ∉ (K.support : Set X)
    rw [hSupp]
    exact not_not.symm
  let : IsIso (g ∣_ W.outside) := hU.symm ▸ Blowup.Complement.Construction.globalBlowup_supportComplement_isIso K hK
  let e : (g ⁻¹ᵁ W.outside).toScheme ≅ W.outside.toScheme := asIso (g ∣_ W.outside)
  let b : W.outside.toScheme ⟶ globalBlowup K hK := e.inv ≫ (g ⁻¹ᵁ W.outside).ι
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (e.inv ≫ (g ⁻¹ᵁ W.outside).ι))
  have hb : IsPullback b (𝟙 W.outside.toScheme) g W.outside.ι := by
    apply (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · rw [Category.id_comp]
      change (e.inv ≫ (g ⁻¹ᵁ W.outside).ι) ≫ g = _
      rw [Category.assoc, ← morphismRestrict_ι]
      exact e.inv_hom_id_assoc _
    · change g ⁻¹ᵁ W.outside.ι.opensRange = (e.inv ≫ (g ⁻¹ᵁ W.outside).ι).opensRange
      rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]
  exact W.exists_iso_of_cartesian_charts g l b hl hb

#print axioms relativeTwoSectionModification_is_globalBlowup

end
end Mumford.Cubic.Toric
