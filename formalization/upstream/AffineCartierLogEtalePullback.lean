import MumfordUpstream.AffineTildePullback
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import Mumford.CubicLogNumeratorFlat

/-! The actual affine Cartier logarithmic module commutes with
étale pullback of its principal equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open Mumford.Cubic
open MumfordUpstream.AffineQuasiCoherentSectionMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def affineCartierLogNumeratorTildeIso (A : Type) [CommRing A] [Algebra ℂ A]
    [Module.Free A Ω[A⁄ℂ]] (q : ℕ) (t : A) (ht : IsRegular t) :
    (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (logNumeratorLattice (K := ℂ) q t)) ≅
      affineCartierLogModule A q t ht := by
  let M := affineCartierLogModule A q t ht
  let : IsIso M.fromTildeΓ := affineCartierLogModule_fromTilde_isIso A q t ht
  exact (tilde.functor _).mapIso (affineLogNumeratorModuleEquiv A q t ht).toModuleIso ≪≫
    asIso M.fromTildeΓ

/-- Pullback on the affine spectra identifies the actual native
Cartier log module with that of the pulled-back principal divisor. -/
def affineCartierLogEtalePullbackIso
    [Module.Free A Ω[A⁄ℂ]] [Module.Free B Ω[B⁄ℂ]]
    (f : A →ₐ[ℂ] B) (hf : f.toRingHom.Etale) (q : ℕ) (t : A)
    (ht : IsRegular t) (ht' : IsRegular (f t)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f.toRingHom))).obj
      (affineCartierLogModule A q t ht) ≅ affineCartierLogModule B q (f t) ht' := by
  let φ := CommRingCat.ofHom f.toRingHom
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
  let : Algebra.Etale A B := hf.toAlgebra
  let M := ModuleCat.of A (logNumeratorLattice (K := ℂ) q t)
  let N := ModuleCat.of B (logNumeratorLattice (K := ℂ) q (f t))
  let g := Scheme.Modules.pullback (Spec.map φ)
  let e := logNumeratorRestriction_isBaseChange (K := ℂ) (B := B) q t
  let E : (ModuleCat.extendScalars f.toRingHom).obj M ≅ N := e.equiv.toModuleIso
  exact g.mapIso (affineCartierLogNumeratorTildeIso A q t ht).symm ≪≫
    (pullbackTildeIso φ).app M ≪≫ (tilde.functor _).mapIso E ≪≫
    affineCartierLogNumeratorTildeIso B q (f t) ht'

#print axioms affineCartierLogEtalePullbackIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
