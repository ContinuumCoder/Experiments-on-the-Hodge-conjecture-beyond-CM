import MumfordUpstream.ConormalKernelSheafPullbackFrame
import MumfordUpstream.AffineOpenPullbackSquareSections
import MumfordUpstream.AffinePullbackMapIsoOfReadout
import Mumford.CubicLogNumeratorFlat

/-! On principal affine charts, the actual conormal kernel map
is the proven étale extension of scalars of the numerator module. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic AffineQuasiCoherentSectionMaps
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.PullbackSquareSections.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.SectionPullbackComposition.BundleCycles
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

attribute [local instance] sectionAlgebra

private abbrev S {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj (kernel (conormalWedgePresheaf Z i q))

/-- Base change of the actual conormal kernel is an isomorphism
over an affine chart with the two verified numerator presentations. -/
theorem conormalKernelSheafPullback_isIso_affineChart
    {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    (h : g ≫ c = d ≫ f.left) (U : Y.left.affineOpens) (V : X.left.affineOpens)
    (hV : V.1 ≤ f.left ⁻¹ᵁ U.1) (q : ℕ) (t : Γ(Y.left,U.1))
    (hI : conormalIdeal Y c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (hJ : conormalIdeal X d (op V.1) = Ideal.span {conormalChartCoefficient f hV t})
    (hs : IsRegular (conormalChartCoefficient f hV t))
    [Module.Free Γ(Y.left,U.1) Ω[Γ(Y.left,U.1)⁄ℂ]]
    (hef : (conormalChartCoefficient f hV).toRingHom.Etale)
    [((Scheme.Modules.pullback U.2.fromSpec).obj (S c q)).IsQuasicoherent]
    [((Scheme.Modules.pullback V.2.fromSpec).obj (S d q)).IsQuasicoherent]
    (hU : Function.Bijective (conormalKernelSheafFrame Y c q U.1 t hI ht))
    (hV' : Function.Bijective (conormalKernelSheafFrame X d q V.1 (conormalChartCoefficient f hV t) hJ hs)) :
    IsIso ((Scheme.Modules.pullback V.2.fromSpec).map (conormalKernelSheafPullback c d f g h q)) := by
  let A := Γ(Y.left,U.1)
  let B := Γ(X.left,V.1)
  let a := conormalChartCoefficient f hV
  let u := f.left.appLE U.1 V.1 hV
  let i := U.2.fromSpec
  let e := V.2.fromSpec
  let j := Spec.map u
  let P := @Scheme.Modules.pullback.{0}
  let L := S c q
  let N := S d q
  let K := conormalKernelSheafPullback c d f g h q
  let : Algebra A B := a.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (a.commutes z).symm)
  let : Algebra.Etale A B := hef.toAlgebra
  let D := ModuleCat.of A (logNumeratorLattice (K := ℂ) q t)
  let D' := ModuleCat.of B (logNumeratorLattice (K := ℂ) q (a t))
  let H := logNumeratorRestriction_isBaseChange (K := ℂ) (B := B) q t
  let E₁ : (ModuleCat.extendScalars u.hom).obj D ≅ D' := H.equiv.toModuleIso
  let a₀ := conormalKernelSheafFrame Y c q U.1 t hI ht
  let b₀ := conormalKernelSheafFrame X d q V.1 (a t) hJ hs
  let a' : D ≅ (moduleSpecΓFunctor (R := A)).obj ((P i).obj L) :=
    (LinearEquiv.ofBijective a₀ hU).toModuleIso ≪≫ affineOpenModulePullbackSectionsIso U L
  let b' : D' ≅ (moduleSpecΓFunctor (R := B)).obj ((P e).obj N) :=
    (LinearEquiv.ofBijective b₀ hV').toModuleIso ≪≫ affineOpenModulePullbackSectionsIso V N
  let hSquare : e ≫ f.left = j ≫ i := (U.2.SpecMap_appLE_fromSpec f.left V.2 hV).symm
  let C := modulePullbackSquareIso f.left e i j hSquare L
  let m := C.inv ≫ (P e).map K
  let ΓB := moduleSpecΓFunctor (R := B)
  have hReadout (w : D) :
      ΓB.map m (affineModuleSectionPullback u ((P i).obj L) (a'.hom w)) =
        b'.hom (E₁.hom (ModuleCat.ExtendRestrictScalarsAdj.Unit.map u.hom (X := D) w)) := by
    let x := moduleSectionPullbackToOpen f.left L U.1 V.1 hV (a₀ w)
    let l := affineOpenModuleSectionPullback V ((P f.left).obj L) x
    have h₁ : ΓB.map C.hom l = affineModuleSectionPullback u ((P i).obj L) (a'.hom w) :=
      affineOpenModulePullbackSquare_section f.left U V hV L (a₀ w)
    have h₂ : (ΓB.map C.inv) (ΓB.map C.hom l) = l :=
      ConcreteCategory.congr_hom (ΓB.mapIso C).hom_inv_id l
    have h₃ := affineOpenModuleSectionPullback_naturality V K x
    have h₄ := conormalKernelSheafPullback_frame c d f g h hV q t hI ht hJ hs w
    have h₅ : E₁.hom (ModuleCat.ExtendRestrictScalarsAdj.Unit.map u.hom (X := D) w) =
        logNumeratorRestriction (K := ℂ) (B := B) q t w := by
      change H.equiv (1 ⊗ₜ[A] w) = _
      rw [H.equiv_tmul, one_smul]
    change ΓB.map m (affineModuleSectionPullback u ((P i).obj L) (a'.hom w)) =
      affineOpenModuleSectionPullback V N (b₀ (E₁.hom
        (ModuleCat.ExtendRestrictScalarsAdj.Unit.map u.hom (X := D) w)))
    rw [← h₁, Functor.map_comp, ConcreteCategory.comp_apply, h₂, h₅]
    exact h₃.trans (congrArg (affineOpenModuleSectionPullback V N) h₄)
  have hm : IsIso m := affinePullbackMap_isIso_of_readout u a' b' E₁ m hReadout
  exact IsIso.of_isIso_comp_left C.inv ((P e).map K)

#print axioms conormalKernelSheafPullback_isIso_affineChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
