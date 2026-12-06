import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.FunctorialMap
import OAI.AlgebraicGeometry.Resolution.Blowups.Disjoint.FactorBlowupIso

/-! An involution preserving a blowup center lifts to the actual blowup. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.Data.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem exists_involutionLift_globalBlowup {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ X) (hs : s ≫ s = 𝟙 X)
    (I : X.IdealSheafData) (hI : I ≠ ⊥) (hInvariant : I.comap s = I) :
    ∃ t : globalBlowup I hI ⟶ globalBlowup I hI,
      t ≫ globalBlowupToBase I hI = globalBlowupToBase I hI ≫ s ∧
      t ≫ t = 𝟙 _ := by
  let π := globalBlowupToBase I hI
  have hIπ : I.comap π ≠ ⊥ :=
    GlobalBlowup.Nonzero.Construction.globalBlowup_totalIdeal_ne_bot I I hI hI
  have hEq : I.comap (π ≫ s) = I.comap π := by
    rw [Scheme.IdealSheafData.comap_comp,hInvariant]
  have hIπs : I.comap (π ≫ s) ≠ ⊥ := hEq.symm ▸ hIπ
  let t := GlobalBlowup.Local.Construction.globalBlowupUniversalLift I hI (π ≫ s) hIπs (by
    rw [hEq]
    exact Global.ExceptionalPrincipality.Construction.globalBlowup_center_locallyPrincipal I hI)
  have ht : t ≫ π = π ≫ s := GlobalBlowup.Local.Construction.globalBlowupUniversalLift_over I hI _ _ _
  refine ⟨t,ht,?_⟩
  apply GlobalBlowup.Local.Construction.globalBlowup_hom_ext I hI π hIπ
  · rw [Category.assoc,ht,← Category.assoc,ht,Category.assoc,hs,Category.comp_id]
  · exact Category.id_comp _

/-- A marked open disjoint from an invariant center retains its original
scheme and action through the corresponding blowup. -/
theorem exists_marked_involutionLift_globalBlowup {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ X) (hs : s ≫ s = 𝟙 X)
    (I : X.IdealSheafData) (hI : I ≠ ⊥) (hInvariant : I.comap s = I)
    (O : X.Opens) (hO : O ≤ I.support.compl) (s₀ : O.toScheme ⟶ O.toScheme)
    (hS : s₀ ≫ O.ι = O.ι ≫ s) :
    ∃ (v : O.toScheme ⟶ globalBlowup I hI) (t : globalBlowup I hI ⟶ globalBlowup I hI),
      IsOpenImmersion v ∧
      IsPullback (𝟙 O.toScheme) v O.ι (globalBlowupToBase I hI) ∧
      t ≫ globalBlowupToBase I hI = globalBlowupToBase I hI ≫ s ∧
      t ≫ t = 𝟙 _ ∧ v ≫ t = s₀ ≫ v := by
  obtain ⟨t,ht,hSq⟩ := exists_involutionLift_globalBlowup s hs I hI hInvariant
  let π := globalBlowupToBase I hI
  let Q := π ∣_ O
  let k := (π ⁻¹ᵁ O).ι
  let : IsIso Q := Blowup.Complement.Construction.globalBlowup_isIso_on_open I hI O hO
  let v := inv Q ≫ k
  have hA : IsPullback (𝟙 O.toScheme) (inv Q) (𝟙 O.toScheme) Q :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, IsIso.inv_hom_id]⟩
  have hB : IsPullback Q k O.ι π := isPullback_morphismRestrict π O
  have hC : IsPullback (𝟙 O.toScheme) v O.ι π := by
    simpa only [v, Category.id_comp] using hA.paste_vert hB
  have hv : v ≫ π = O.ι := hC.w.symm.trans (Category.id_comp _)
  have hEq : s₀ ≫ O.ι = (v ≫ t) ≫ π := by
    change t ≫ π = π ≫ s at ht
    rw [hS,Category.assoc,ht,← Category.assoc,hv]
  let l := hC.lift s₀ (v ≫ t) hEq
  have hl : l = s₀ := (Category.comp_id l).symm.trans (hC.lift_fst _ _ _)
  refine ⟨v,t,?_,hC,ht,hSq,?_⟩
  · dsimp only [v,k]
    infer_instance
  · exact (hC.lift_snd _ _ _).symm.trans (congrArg (fun a => a ≫ v) hl)

private theorem comap_twice_of_involution {X : Scheme} (s : X ⟶ X) (hs : s ≫ s = 𝟙 X)
    (I : X.IdealSheafData) : (I.comap s).comap s = I := by
  rw [← Scheme.IdealSheafData.comap_comp, hs, Scheme.IdealSheafData.comap_id]

/-- The product of a center ideal and its transform by an involution is
invariant, and still avoids any invariant marked open avoided by the center. -/
theorem invariantOrbitCenter {X : Scheme} [IsIntegral X]
    (s : X ⟶ X) (hs : s ≫ s = 𝟙 X)
    (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (O : X.Opens) (hO : O ≤ I.support.compl) (hS : Set.MapsTo s O O) :
    let K := I * I.comap s
    K ≠ ⊥ ∧ K.comap s = K ∧ O ≤ K.support.compl := by
  have hTwice := comap_twice_of_involution s hs I
  have hIs : I.comap s ≠ ⊥ := by
    intro h
    apply hI
    rw [h, Scheme.IdealSheafData.comap_bot] at hTwice
    exact hTwice.symm
  dsimp only
  refine ⟨Integral.IdealSheafProducts.Construction.idealSheaf_mul_ne_bot _ _ hI hIs, ?_, ?_⟩
  · rw [IdealSheaf.ProductPullback.Construction.idealSheaf_comap_mul,hTwice,mul_comm]
  · intro x hx
    rw [Scheme.IdealSheafData.support_mul]
    change x ∉ ((I.support ⊔ (I.comap s).support : TopologicalSpace.Closeds X) : Set X)
    rw [TopologicalSpace.Closeds.coe_sup]
    rintro (h | h)
    · exact hO hx h
    · rw [Scheme.IdealSheafData.support_comap] at h
      exact hO (hS hx) h

/-- For disjoint centers exchanged by an involution the invariant product
blowup agrees with blowing up the two centers successively. -/
theorem exists_disjointOrbitBlowup_involution {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ X) (hs : s ≫ s = 𝟙 X) (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (hIs : I.comap s ≠ ⊥) (hDisj : I ⊔ I.comap s = ⊤) :
    let D := Disjoint.FactorBlowupIso.Construction.disjointFactorBlowup I (I.comap s) hI hIs
    let p := Disjoint.FactorBlowupIso.Construction.disjointFactorBlowupToBase I (I.comap s) hI hIs
    ∃ d : D ⟶ D, d ≫ p = p ≫ s ∧ d ≫ d = 𝟙 D := by
  let K := I * I.comap s
  have hK : K ≠ ⊥ := Integral.IdealSheafProducts.Construction.idealSheaf_mul_ne_bot _ _ hI hIs
  have hInv : K.comap s = K := by
    dsimp only [K]
    rw [IdealSheaf.ProductPullback.Construction.idealSheaf_comap_mul,
      comap_twice_of_involution s hs I,mul_comm]
  obtain ⟨t,ht,htSq⟩ := exists_involutionLift_globalBlowup s hs K hK hInv
  obtain ⟨e,he⟩ := Disjoint.FactorBlowupIso.Construction.exists_disjointFactorBlowup_iso
    I (I.comap s) hI hIs hDisj
  change ∃ d, d ≫ _ = _ ∧ d ≫ d = 𝟙 _
  refine ⟨e.hom ≫ t ≫ e.inv,?_,?_⟩
  · rw [← he,Category.assoc,Category.assoc, Iso.inv_hom_id_assoc,ht,← Category.assoc]
  · rw [Category.assoc,Category.assoc, Iso.inv_hom_id_assoc,← Category.assoc t,htSq,
      Category.id_comp,Iso.hom_inv_id]

#print axioms exists_involutionLift_globalBlowup
#print axioms exists_marked_involutionLift_globalBlowup
#print axioms invariantOrbitCenter
#print axioms exists_disjointOrbitBlowup_involution

end
end MumfordUpstream
