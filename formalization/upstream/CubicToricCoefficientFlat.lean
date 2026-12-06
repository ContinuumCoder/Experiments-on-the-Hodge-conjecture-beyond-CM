import Mumford.CubicToricCoefficientLineBundle
import Mumford.CubicToricZeroPoleH1
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Spec.FlatCohomologyBaseChange

/-! The Newton coefficient vanishings persist on actual flat affine
pullbacks, in particular on the common étale charts of the compact model. -/

namespace MumfordUpstream.CubicToricCoefficientFlat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyFunctor.ZariskiCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
universe u

theorem rayHeight_flatPullback_cohomology {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]
    (H : IsPullback a b witnessNewtonToAmbient g) (k : RayHeight.RayHeight) (n : ℕ)
    (h : IsZero ((Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) (n+1)).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (RayHeight.witnessToricCoefficientModule k)))) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology P) (n+1)).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj
        ((Scheme.Modules.pullback a).obj (RayHeight.witnessToricCoefficientModule k)))) := by
  letI : IsAffine ambientNewtonSpace := inferInstanceAs (IsAffine (Spec (CommRingCat.of NewtonAmbientRing)))
  let L := coefficientLineBundle k
  let f := witnessNewtonToAmbient
  let c := Spec.CoefficientCechComparison.specBaseCoefficientMap g
  let C := (coefficientCohomologyFunctor f.appTop.hom (n+1)).obj L.sheaf
  let D := (coefficientCohomologyFunctor (Spec.CoefficientCechComparison.specPullbackCoefficientMap (b := b))
    (n+1)).obj (L.pullback a).sheaf
  letI : Algebra Γ(ambientNewtonSpace, ⊤) B := c.toAlgebra
  have hflat : Module.Flat Γ(ambientNewtonSpace, ⊤) B := by
    show RingHom.Flat c
    exact g.flat_appTop.comp (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom))
  let e := Spec.FlatCohomologyBaseChange.specFlatLineBundleCohomologyBaseChangeIso H L
    witnessNewtonMaximalOpens witnessNewtonMaximalOpens_cover
    (fun i => isAffineOpen_opensRange (witnessNewtonFaceOpen (maximalFace i)))
    (fun i => ⟨coefficientFaceFrame k (maximalFace i)⟩) hflat n
  let G := Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor Γ(ambientNewtonSpace, ⊤) B
  have hC : IsZero C := ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h)
  have hD : IsZero D := (G.map_isZero hC).of_iso e.symm
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hD)

theorem zeroPole_flatPullback_cohomology {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) (n : ℕ)
    (h : IsZero ((Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) (n+1)).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (zeroPoleCoefficient k)))) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology P) (n+1)).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  rayHeight_flatPullback_cohomology H (zeroPoleHeight k) n h

theorem zeroPole_flatPullback_H1_zero {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology P) 1).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  zeroPole_flatPullback_cohomology H k 0 (witnessToricZeroPoleCoefficient_H1_zero k)

theorem zeroPole_flatPullback_H2_zero {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology P) 2).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  zeroPole_flatPullback_cohomology H k 1 (witnessToricZeroPoleCoefficient_H2_zero k)

#print axioms zeroPole_flatPullback_H1_zero
#print axioms zeroPole_flatPullback_H2_zero

end
end MumfordUpstream.CubicToricCoefficientFlat
