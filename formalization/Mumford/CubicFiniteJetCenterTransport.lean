import Mumford.CubicFiniteJetAutomorphism
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.Away.Basic

/-! Transport finite-order centers through a polynomial coordinate
change with identity linear part. Inverting one element congruent to
one at the origin identifies the two extended center ideals. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 6500000

variable {R : Type*} [CommRing R] (I J : Ideal R) (φ : R →+* R)

theorem tangentCenter_bounds (h : ∀ x, φ x - x ∈ I^2) (n : ℕ)
    (hLo : I^n ≤ J) (hHi : J ≤ I) :
    I^n ≤ J.comap φ ∧ J.comap φ ≤ I := by
  constructor
  · intro x hx
    exact hLo ((of_tangent_mem_pow_iff I φ h n x).mpr hx)
  · intro x hx
    have hx' : φ x ∈ I^1 := by simpa only [pow_one] using hHi hx
    simpa only [pow_one] using (of_tangent_mem_pow_iff I φ h 1 x).mp hx'

theorem tangentCenter_map_comap (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (hLo : I^n ≤ J)
    {S : Type*} [CommRing S] (f : R →+* S) (hOrigin : I.map (f.comp φ) = I.map f) :
    (J.comap φ).map (f.comp φ) = J.map f := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_map_of_mem f hx
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨g,hg⟩ := of_tangent_preimage_jet I φ h n x
    have hφg : φ g ∈ J := by
      have hAdd := Ideal.add_mem J (hLo hg) hx
      rwa [sub_add_cancel] at hAdd
    have hTerm : f (φ g) ∈ (J.comap φ).map (f.comp φ) :=
      Ideal.mem_map_of_mem (f.comp φ) hφg
    have hp : (I^n).map f = (I^n).map (f.comp φ) := by
      simpa only [Ideal.map_pow,hOrigin]
    have hPow : (I^n).map (f.comp φ) ≤ (J.comap φ).map (f.comp φ) :=
      Ideal.map_mono (fun x hx => hLo ((of_tangent_mem_pow_iff I φ h n x).mpr hx))
    have hErr : f (φ g - x) ∈ (J.comap φ).map (f.comp φ) :=
      hPow (hp ▸ Ideal.mem_map_of_mem f hg)
    have hy := Ideal.sub_mem ((J.comap φ).map (f.comp φ)) hTerm hErr
    change f x ∈ (J.comap φ).map (f.comp φ)
    simpa [map_sub] using hy

open scoped Pointwise in
theorem tangentOrigin_on_open (h : ∀ x, φ x - x ∈ I^2) (hFinite : I.FG) :
    ∃ d : R, d - 1 ∈ I ∧
      ∀ (S : Type*) [CommRing S] (f : R →+* S), IsUnit (f d) →
        I.map (f.comp φ) = I.map f := by
  have hMap : I.map φ ≤ I := by
    simpa only [pow_one] using of_tangent_map_pow I φ h 1
  have hLe : I ≤ I.map φ ⊔ I • I := by
    rw [Ideal.smul_eq_mul,← pow_two]
    intro x hx
    have hm : φ x ∈ I.map φ ⊔ I^2 := (le_sup_left : I.map φ ≤ I.map φ ⊔ I^2) (Ideal.mem_map_of_mem φ hx)
    have hd : φ x - x ∈ I.map φ ⊔ I^2 := (le_sup_right : I^2 ≤ I.map φ ⊔ I^2) (h x)
    have hSub := Ideal.sub_mem (I.map φ ⊔ I^2) hm hd
    simpa using hSub
  obtain ⟨d,hd,hD⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (N := (I.map φ : Submodule R R)) (N' := I) (P := I) hFinite le_rfl hLe
  refine ⟨d,hd,?_⟩
  intro S _ f hUnit
  rw [← Ideal.map_map]
  apply le_antisymm (Ideal.map_mono hMap)
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hdx : d*x ∈ I.map φ := hD (Submodule.smul_mem_pointwise_smul x d I hx)
  have hMapped : f (d*x) ∈ (I.map φ).map f := Ideal.mem_map_of_mem f hdx
  rw [map_mul] at hMapped
  change f x ∈ (I.map φ).map f
  exact (Ideal.unit_mul_mem_iff_mem _ hUnit).mp hMapped

theorem tangentOrigin_localized (h : ∀ x, φ x - x ∈ I^2) (hFinite : I.FG) :
    ∃ d : R, d - 1 ∈ I ∧
      I.map ((algebraMap R (Localization.Away d)).comp φ) =
        I.map (algebraMap R (Localization.Away d)) := by
  obtain ⟨d,hd,hMap⟩ := tangentOrigin_on_open I φ h hFinite
  exact ⟨d,hd,hMap _ _ (IsLocalization.Away.algebraMap_isUnit d)⟩

/-- There is an origin-containing principal open on which the
transported finite-order center pulls back to the given one. -/
theorem tangentCenter_localized (h : ∀ x, φ x - x ∈ I^2) (hFinite : I.FG)
    (n : ℕ) (hLo : I^n ≤ J) :
    ∃ d : R, d - 1 ∈ I ∧
      (J.comap φ).map ((algebraMap R (Localization.Away d)).comp φ) =
        J.map (algebraMap R (Localization.Away d)) := by
  obtain ⟨d,hd,hOrigin⟩ := tangentOrigin_localized I φ h hFinite
  exact ⟨d,hd,tangentCenter_map_comap I J φ h n hLo _ hOrigin⟩

#print axioms tangentCenter_localized

end
end Mumford.Cubic.Toric
