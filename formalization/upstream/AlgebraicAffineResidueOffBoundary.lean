import MumfordUpstream.AlgebraicAffineResidueSheafExactness
import Mumford.CubicHypersurfaceTangentBasis
import Mumford.CubicLogNumeratorBaseChange

/-! On an affine open outside the boundary, the same residue sheaf
sequence is available with boundary equation equal to one. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem coefficientExteriorMap_surjective_of_surjective
    {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (h : Function.Surjective (algebraMap A B)) (q : ℕ) : Function.Surjective (coefficientExteriorMap K A B q) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← @Submodule.restrictScalars_top A B, ← exteriorPower.ιMulti_span B q Ω[B⁄K],
    Submodule.restrictScalars_span _ _ h, Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  have hD := KaehlerDifferential.map_surjective_of_surjective K K A B h
  choose w hw using fun i => hD (v i)
  refine ⟨exteriorPower.ιMulti A q w,?_⟩
  rw [coefficientExteriorMap_mk]
  exact congrArg (exteriorPower.ιMulti B q) (funext hw)

private theorem logNumeratorLattice_one {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (q : ℕ) :
    logNumeratorLattice (K := K) q (1 : A) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro w
  exact (mem_logNumeratorLattice q 1 w).mpr
    ⟨0, by simp⟩

private theorem logNumeratorLift_one {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (q : ℕ) (g : A) :
    Function.Surjective (logNumeratorRestriction (K := K) (B := hypersurfaceRing g) q (1 : A)) := by
  intro w
  obtain ⟨z,hz⟩ := coefficientExteriorMap_surjective_of_surjective (K := K) (B := hypersurfaceRing g)
    Ideal.Quotient.mk_surjective q w.val
  refine ⟨⟨z, by rw [logNumeratorLattice_one]; trivial⟩, ?_⟩
  exact Subtype.ext hz

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι]

/-- A regular principal hypersurface with a normal frame gives the
crossing data on the locus where the exceptional divisor is empty. -/
def withoutBoundary (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (g : A)
    (hNormal : D ℂ A g = b i) (hg : IsRegular g) : AffineCrossingData A ι where
  g := g
  t := 1
  normalIndex := i
  frame := b
  normalDerivative := hNormal
  normalRegular := hg
  boundaryRegular := isUnit_one.isRegular
  boundaryRegularOnStrict := by rw [map_one]; exact isUnit_one.isRegular
  normalRegularOnBoundary := by
    have h : (Ideal.span ({(1 : A)} : Set A)) = ⊤ := Ideal.span_singleton_one
    let : Subsingleton (hypersurfaceRing (1 : A)) := Ideal.Quotient.subsingleton_iff.mpr h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  numeratorLift := fun q => logNumeratorLift_one q g
  tangentFrame := hypersurfaceTangentBasis b i g hNormal

theorem withoutBoundary_shortExact [LinearOrder ι] (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (g : A)
    (hNormal : D ℂ A g = b i) (hg : IsRegular g) (q : ℕ) :
    ((withoutBoundary b i g hNormal hg).logResidueShortComplex q).ShortExact :=
  (withoutBoundary b i g hNormal hg).logResidueShortComplex_shortExact q

#print axioms withoutBoundary_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
