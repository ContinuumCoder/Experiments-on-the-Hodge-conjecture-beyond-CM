import MumfordUpstream.CartierAffineDualTensorBijection
import MumfordUpstream.CubicProjectiveTensorSectionLinear
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import MumfordUpstream.AlgebraicExteriorModuleSheaf

/-! The ordinary double-pole sheaf on an affine chart has the
native exterior numerator in the normalized dual Cartier frame. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.CubicProjectiveExteriorSectionsIso
open MumfordUpstream.CubicProjectiveFreeSections
open MumfordUpstream.CubicProjectiveTensorSectionLinear

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

local instance algebraicDoublePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

/-- An affine chart given as an actual open immersion has the
same exterior forms before and after sheafification. -/
theorem nativeExteriorSection_bijective_of_affine_embedding
    {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left] [IsAffine X.left]
    {I : Type} [Fintype I] [LinearOrder I]
    (b : Module.Basis I (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ]) (n : ℕ) :
    Function.Bijective (nativeExteriorSection Y n (f.left ''ᵁ ⊤)) := by
  let U : X.left.Opens := ⊤
  let E := Exterior.OpenSheaf.exteriorOpenSheafIso f n
  let F := sectionEvaluation X.left U
  let e := (F.mapIso E).hom
  let g := Open.ExteriorPresheaf.exteriorOpenModuleMap f n (op U)
  let : IsIso g := Open.ExteriorPresheaf.exteriorOpenModuleMap_isIso f n (op U)
  have hX := affineNativeExteriorSection_bijective X b n
  let t := nativeExteriorSection Y n (f.left ''ᵁ U)
  have hh : (fun x => e (t x)) = fun x => nativeExteriorSection X n U (g x) :=
    funext (nativeExteriorSection_openImmersion f n U)
  have hcomp : Function.Bijective (fun x => e (t x)) :=
    hh.symm ▸ hX.comp (ConcreteCategory.bijective_of_isIso g)
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact hcomp.1 (congrArg e hab)
  · intro y
    obtain ⟨x,hx⟩ := hcomp.2 (e y)
    exact ⟨x,(ConcreteCategory.bijective_of_isIso e).1 hx⟩

variable {Z : Over complexBase} {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (U : Z.left.affineOpens) (t : Γ(Z.left,U.1))
  (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)

private abbrev P := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)

/-- A numerator multiplied by the square of the normalized inverse
ideal section gives the actual double-pole section. -/
def ordinaryDoublePoleSectionEquiv (q : ℕ)
    (h : Function.Bijective (nativeExteriorSection Z q U.1)) :
    exteriorForms Z q (op U.1) ≃ₗ[Γ(Z.left,U.1)]
      Γ(exteriorModuleSheaf Z q ⊗ (P c ⊗ P c),U.1) := by
  let N := exteriorModuleSheaf Z q
  let z := affineCartierNormalizedDual c U t hI ht
  let θ : Γ(N,U.1) →ₗ[Γ(Z.left,U.1)] Γ(N ⊗ (P c ⊗ P c),U.1) :=
    tensorSectionLinearLeft N (P c ⊗ P c) U.1
    (TensorSections.tensorSection (P c) (P c) U.1 z z)
  let α : exteriorForms Z q (op U.1) →ₗ[Γ(Z.left,U.1)] Γ(N,U.1) :=
    nativeExteriorSectionLinearMap Z q U.1
  let f : exteriorForms Z q (op U.1) →ₗ[Γ(Z.left,U.1)] Γ(N ⊗ (P c ⊗ P c),U.1) := θ.comp α
  apply LinearEquiv.ofBijective f
  exact (affineCartierNormalizedDual_squaredTensor_bijective c N U t hI ht).comp h

theorem ordinaryDoublePoleSectionEquiv_apply (q : ℕ)
    (h : Function.Bijective (nativeExteriorSection Z q U.1)) (x : exteriorForms Z q (op U.1)) :
    ordinaryDoublePoleSectionEquiv c U t hI ht q h x =
      TensorSections.tensorSection (exteriorModuleSheaf Z q) (P c ⊗ P c) U.1
        (nativeExteriorSection Z q U.1 x)
        (TensorSections.tensorSection (P c) (P c) U.1
          (affineCartierNormalizedDual c U t hI ht) (affineCartierNormalizedDual c U t hI ht)) := rfl

#print axioms nativeExteriorSection_bijective_of_affine_embedding
#print axioms ordinaryDoublePoleSectionEquiv

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
