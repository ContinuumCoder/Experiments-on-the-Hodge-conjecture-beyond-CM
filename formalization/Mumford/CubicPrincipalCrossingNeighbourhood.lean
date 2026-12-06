import Mumford.CubicFaithfullyFlatPrincipalChart
import Mumford.CubicHypersurfaceZariskiFrame

/-! A Zariski neighbourhood with a normal frame and a faithfully flat
restriction of a pointed étale chart. -/

namespace Mumford.Cubic

open KaehlerDifferential Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Fintype ι]

/-- A principal affine neighbourhood of the image of the marked point
has an adapted ambient and tangent frame. Its principal open lies wholly
inside the image of the covering morphism. -/
theorem exists_principal_neighbourhood_with_normalFrame [Module.Flat A B] [Algebra.FinitePresentation A B]
    (b : Basis ι A Ω[A⁄K]) (d : Basis κ B Ω[B⁄K]) (j : κ) (g : A)
    (hd : D K B (algebraMap A B g) = d j) (q : PrimeSpectrum B) :
    ∃ (a : A) (i : ι),
      PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆ Set.range (PrimeSpectrum.comap (algebraMap A B)) ∧
      let R := Localization.Away a
      let g' := algebraMap A R g
      ∃ e : Basis ι R Ω[R⁄K],
        D K R g' = e i ∧ Nonempty (Basis (TangentVariables i) (hypersurfaceRing g') Ω[hypersurfaceRing g'⁄K]) := by
  obtain ⟨a, hqa, hCover⟩ := exists_principal_neighbourhood_of_flatImage (A := A) q
  obtain ⟨i,hi⟩ := hypersurfaceNormalPivot_notMem_of_etaleFrame b d j g hd q.asIdeal q.isPrime.ne_top
  let p := b.coord i (D K A g)
  let s := a * p
  have hp : PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum A)) := hi
  have hs : PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) := by
    change _ ∈ (PrimeSpectrum.basicOpen (a*p) : Set (PrimeSpectrum A))
    rw [PrimeSpectrum.basicOpen_mul]
    exact ⟨hqa,hp⟩
  have hSub : (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ⊆ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
    change (PrimeSpectrum.basicOpen (a*p) : Set (PrimeSpectrum A)) ⊆ _
    rw [PrimeSpectrum.basicOpen_mul]
    exact fun _ h => h.1
  refine ⟨s,i,hs,hSub.trans hCover,?_⟩
  let R := Localization.Away s
  let : Algebra.Etale A R := Algebra.Etale.of_isLocalizationAway s
  exact exists_hypersurfaceFrame_of_etaleUnitPivot (B := R) b i g
    (IsLocalization.Away.isUnit_of_dvd s (show p ∣ s from dvd_mul_left p a))

#print axioms exists_principal_neighbourhood_with_normalFrame

end
end Mumford.Cubic
