import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! A principal open contained in the image of an étale affine chart
is covered faithfully flatly by the corresponding principal localization. -/

namespace Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B C T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower A B T] [IsScalarTower A C T]

theorem principalLocalization_isPushout (a : A)
    [IsLocalization.Away a C] [IsLocalization.Away (algebraMap A B a) T] :
    Algebra.IsPushout A C B T := by
  let : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) T := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    infer_instance
  exact (Algebra.isPushout_of_isLocalization (Submonoid.powers a) C B T).symm

theorem principalLocalization_etale [Algebra.Etale A B] (a : A)
    [IsLocalization.Away a C] [IsLocalization.Away (algebraMap A B a) T] : Algebra.Etale C T := by
  let : Algebra.IsPushout A C B T := principalLocalization_isPushout a
  exact Algebra.Etale.of_equiv (Algebra.IsPushout.equiv A C B T)

theorem exists_principal_neighbourhood_of_flatImage [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : PrimeSpectrum B) : ∃ a : A,
    PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
  let : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  have ho := (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := A) (S := B)).isOpen_range
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,hq,ha⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (show PrimeSpectrum.comap (algebraMap A B) q ∈
      Set.range (PrimeSpectrum.comap (algebraMap A B)) from ⟨q,rfl⟩) ho
  exact ⟨a,hq,ha⟩

theorem principalLocalization_faithful_of_flatImage [Module.Flat A B] (a : A)
    [IsLocalization.Away a C] [IsLocalization.Away (algebraMap A B a) T]
    (h : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A B))) :
    Module.FaithfullyFlat C T := by
  have hPush : Algebra.IsPushout A C B T := principalLocalization_isPushout a
  let : Module.Flat C T := Module.Flat.isBaseChange A C B T hPush.out
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let p₀ := PrimeSpectrum.comap (algebraMap A C) p
  have hp : p₀ ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
    rw [← PrimeSpectrum.localization_away_comap_range C a]
    exact ⟨p,rfl⟩
  obtain ⟨q,hq⟩ := h hp
  have hq' : q ∈ (PrimeSpectrum.basicOpen (algebraMap A B a) : Set (PrimeSpectrum B)) := by
    change PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
    rw [hq]
    exact hp
  rw [← PrimeSpectrum.localization_away_comap_range T (algebraMap A B a)] at hq'
  obtain ⟨r,hr⟩ := hq'
  refine ⟨r, (PrimeSpectrum.localization_comap_injective C (Submonoid.powers a)) ?_⟩
  calc
    _ = PrimeSpectrum.comap (algebraMap A T) r := by
      rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
    _ = PrimeSpectrum.comap (algebraMap A B) (PrimeSpectrum.comap (algebraMap B T) r) := by
      rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
    _ = _ := by rw [hr, hq]

#print axioms principalLocalization_faithful_of_flatImage
#print axioms principalLocalization_etale
#print axioms exists_principal_neighbourhood_of_flatImage

end
end Mumford.Cubic
