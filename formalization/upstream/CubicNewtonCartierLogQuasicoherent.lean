import MumfordUpstream.CubicNewtonZeroPoleCartier
import Mumford.CubicToricCechAcyclic

/-! The actual Cartier logarithmic terms are quasicoherent on the
Newton modification, so the native affine Čech cover computes their
cohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open Mumford.Cubic Mumford.Cubic.Toric KaehlerDifferential MvPolynomial
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev A := MvPolynomial (Fin 5) ℂ
private abbrev X := witnessNewtonScheme

private def affineModulePresentationFromTilde {R : CommRingCat.{0}} (M : (Spec R).Modules)
    [IsIso M.fromTildeΓ] : M.Presentation := by
  let N := (modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)
  let B : Set N := Set.univ
  let K := LinearMap.ker (Finsupp.linearCombination R ((↑) : B → N))
  let p := presentationTilde N B (by simp [B]) (K : Set (B →₀ R)) (Submodule.span_eq K)
  exact p.ofIsIso M.fromTildeΓ

private theorem newtonExceptionalChart_range (a : Fin 29) :
    Set.range (witnessNewtonPolynomialChart a) = Set.range (openFace (maximalFace a)).ι := by
  let f := witnessNewtonPolynomialChart a
  let g := (openFace (maximalFace a)).ι
  have he : f.opensRange = g.opensRange := by
    let e := Scheme.Spec.mapIso (actualNewtonChartPolynomialEquiv a).toCommRingCatIso.op
    change (e.hom ≫ witnessNewtonFaceOpen (maximalFace a)).opensRange = g.opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact (openFace (maximalFace a)).opensRange_ι.symm
  exact congrArg (fun U : X.Opens => (U : Set X)) he

private def newtonExceptionalChart_iso (a : Fin 29) :
    Spec (.of A) ≅ (openFace (maximalFace a)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (witnessNewtonPolynomialChart a) (openFace (maximalFace a)).ι
    (newtonExceptionalChart_range a)

private def newtonExceptionalLogChart_presentation (q : ℕ) (a : Fin 29) :
    ((newtonExceptionalLogForms q).restrict (openFace (maximalFace a)).ι).Presentation := by
  let f := witnessNewtonPolynomialChart a
  let g := (openFace (maximalFace a)).ι
  let e := newtonExceptionalChart_iso a
  let M := newtonExceptionalLogForms q
  let V := M.restrict f
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis (mvPolynomialBasis ℂ (Fin 5))
  let t := chartExceptionalEquation a
  have ht : IsRegular t :=
    isRegular_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i))
  let N : (Spec (.of A)).Modules := affineCartierLogModule A q t ht
  let eC : V ≅ N := newtonExceptionalLogFormsPolynomialIso a q
  let : IsIso N.fromTildeΓ := affineCartierLogModule_fromTilde_isIso A q t ht
  let C := affineModulePresentationFromTilde N
  let p : V.Presentation := C.ofIsIso eC.inv
  have h : e.inv ≫ f = g := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ (newtonExceptionalChart_range a)
  let he : (V.restrict e.inv) ≅ M.restrict g :=
    ((restrictFunctorComp e.inv f).app M).symm ≪≫ (restrictFunctorCongr h).app M
  exact (presentationRestrict e.inv p).ofIsIso he.hom

/-- The actual zero-pole Cartier log module on the Newton
modification is quasicoherent in every exterior degree. -/
theorem newtonExceptionalLogForms_isQuasicoherent (q : ℕ) :
    (newtonExceptionalLogForms q).IsQuasicoherent := by
  let M := newtonExceptionalLogForms q
  let V (a : Fin 29) := openFace (maximalFace a)
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    { I := Fin 29
      X := V
      coversTop := (Opens.coversTop_iff X V).mpr witnessNewtonMaximalOpens_cover
      presentation := fun a => ?_ }
  let e := overEquiv (V a)
  let u := (V a).sheafOfModulesEquivOverUnit X.ringCatSheaf
  let O := SheafOfModules.unit (X.ringCatSheaf.over (V a))
  let i := e.unitIso.app O ≪≫ e.inverse.mapIso u
  let p := (newtonExceptionalLogChart_presentation q a).map e.inverse i
  let j := e.inverse.mapIso ((overFunctorEquiv (V a)).app M).symm ≪≫
    (e.unitIso.app (M.over (V a))).symm
  exact p.ofIsIso j.hom

/-- The Čech cohomology of the actual Newton affine cover computes
the positive cohomology of the Cartier logarithmic module. -/
def newtonExceptionalLogCechComparison (q n : ℕ) :
    ((cechComplexFunctor witnessNewtonMaximalOpens).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms q)).obj).homology (n+1) ≅
      (Sheaf.functorH (Opens.grothendieckTopology X) (n+1)).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms q)) := by
  let : (newtonExceptionalLogForms q).IsQuasicoherent := newtonExceptionalLogForms_isQuasicoherent q
  exact witnessNewtonCechComparison (newtonExceptionalLogForms q) n

#print axioms newtonExceptionalLogForms_isQuasicoherent
#print axioms newtonExceptionalLogCechComparison

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
