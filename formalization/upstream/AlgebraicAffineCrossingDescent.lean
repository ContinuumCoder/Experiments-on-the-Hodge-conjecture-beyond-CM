import MumfordUpstream.AlgebraicAffineResidueSheafExactness
import Mumford.CubicHypersurfaceTangentBasis
import Mumford.CubicCrossingRegularDescent
import Mumford.CubicLogNumeratorDescent
import Mumford.RegularPrincipalIdealDescent
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! Constructing an affine algebraic residue model on the base of a
faithfully flat étale crossing chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.Etale A B]
  [Fintype ι] [Fintype κ]

omit [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] in
private theorem regular_mod_other_of_etale
    (g t : A) (h : IsRegular (algebraMap A (hypersurfaceRing g) t)) :
    IsRegular (algebraMap B (hypersurfaceRing (algebraMap A B g)) (algebraMap A B t)) := by
  let C := hypersurfaceRing g
  let T := hypersurfaceRing (algebraMap A B g)
  let : Algebra C T := hypersurfaceQuotientAlgebra (A := B) g
  let : Algebra.Etale C T := hypersurfaceQuotient_etale (A := B) g
  exact Mumford.isRegular_algebraMap_of_flat (A := C) (B := T) h

/-- Pullback of the crossing data to an affine étale chart, including
restriction to a principal open. -/
def etaleBaseChange (c : AffineCrossingData A ι) : AffineCrossingData B ι := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  let : Module.Free c.S Ω[c.S⁄ℂ] := Module.Free.of_basis c.tangentFrame
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ A B
  let b := h.basis c.frame
  let g := algebraMap A B c.g
  let t := algebraMap A B c.t
  have hg : D ℂ B g = b c.normalIndex := by
    rw [h.basis_apply, ← c.normalDerivative, KaehlerDifferential.map_D]
  exact {
    g := g
    t := t
    normalIndex := c.normalIndex
    frame := b
    normalDerivative := hg
    normalRegular := Mumford.isRegular_algebraMap_of_flat c.normalRegular
    boundaryRegular := Mumford.isRegular_algebraMap_of_flat c.boundaryRegular
    boundaryRegularOnStrict := regular_mod_other_of_etale c.g c.t c.boundaryRegularOnStrict
    normalRegularOnBoundary := regular_mod_other_of_etale c.t c.g c.normalRegularOnBoundary
    numeratorLift := fun q => strictLogNumeratorLift_of_etaleBaseChange q c.g c.t (c.numeratorLift q)
    tangentFrame := hypersurfaceTangentBasis b c.normalIndex g hg }

variable [Module.FaithfullyFlat A B]

/-- A base frame containing the normal derivative and the affine crossing
upstairs determine an affine residue sequence downstairs. -/
def ofFaithfullyFlatEtale (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (g t : A)
    (hg : D ℂ A g = b i) (c : AffineCrossingData B κ)
    (hG : c.g = algebraMap A B g) (hT : c.t = algebraMap A B t) : AffineCrossingData A ι := by
  let b' := hypersurfaceTangentBasis b i g hg
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis b
  let : Module.Free (hypersurfaceRing g) Ω[hypersurfaceRing g⁄ℂ] := Module.Free.of_basis b'
  refine {
    g := g
    t := t
    normalIndex := i
    frame := b
    normalDerivative := hg
    normalRegular := crossingEquation_isRegular_of_faithfullyFlat g (hG ▸ c.normalRegular)
    boundaryRegular := crossingEquation_isRegular_of_faithfullyFlat t (hT ▸ c.boundaryRegular)
    boundaryRegularOnStrict := crossingEquation_regular_mod_other_of_faithfullyFlat (B := B) g t ?_
    normalRegularOnBoundary := crossingEquation_regular_mod_other_of_faithfullyFlat (B := B) t g ?_
    numeratorLift := fun q => strictLogNumeratorLift_of_faithfullyFlatEtale (B := B) q g t ?_
    tangentFrame := b' }
  · rw [← hG, ← hT]
    exact c.boundaryRegularOnStrict
  · rw [← hT, ← hG]
    exact c.normalRegularOnBoundary
  · rw [← hG, ← hT]
    exact c.numeratorLift q

theorem ofFaithfullyFlatEtale_shortExact [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (g t : A)
    (hg : D ℂ A g = b i) (c : AffineCrossingData B κ)
    (hG : c.g = algebraMap A B g) (hT : c.t = algebraMap A B t) (q : ℕ) :
    ((ofFaithfullyFlatEtale b i g t hg c hG hT).logResidueShortComplex q).ShortExact :=
  (ofFaithfullyFlatEtale b i g t hg c hG hT).logResidueShortComplex_shortExact q

#print axioms ofFaithfullyFlatEtale_shortExact
#print axioms etaleBaseChange

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
