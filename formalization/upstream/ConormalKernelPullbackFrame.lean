import MumfordUpstream.ConormalPresheafPullback
import MumfordUpstream.AlgebraicConormalKernelRestriction

/-! The canonical global pullback reads as extension of exterior
coefficients on each principal affine frame. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

attribute [local instance] sectionAlgebra

variable {X Y : Over complexBase} {E E' : Scheme.{0}}
  (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
  (h : g ≫ c = d ≫ f.left)

private abbrev K {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  kernel (conormalWedgePresheaf Z i q)
private abbrev T {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (conormalIdealPresheaf Z i) (exteriorModulePresheaf Z q)
private abbrev F := Opens.map f.left.base
private abbrev P := PresheafOfModules.pushforward
  (F := F f) f.left.toRingCatSheafHom.hom

/-- The coefficient map from an open in the target to an open
contained in its inverse image. -/
def conormalChartCoefficient {U : Y.left.Opens} {V : X.left.Opens} (i : V ≤ f.left ⁻¹ᵁ U) :
    sectionRing Y (op U) →ₐ[ℂ] sectionRing X (op V) :=
  (sectionRestriction X (homOfLE i).op).comp (sectionPullback f U)

/-- In a pair of principal frames the global raw kernel map is
the native numerator map along the literal coefficient homomorphism. -/
theorem conormalKernelPresheafToPushforward_frame {U : Y.left.Opens} {V : X.left.Opens}
    (i : V ≤ f.left ⁻¹ᵁ U) (q : ℕ) (t : sectionRing Y (op U))
    (hI : conormalIdeal Y c (op U) = Ideal.span {t}) (ht : IsRegular t)
    (hJ : conormalIdeal X d (op V) = Ideal.span {conormalChartCoefficient f i t})
    (hs : IsRegular (conormalChartCoefficient f i t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    letI : Algebra (sectionRing Y (op U)) (sectionRing X (op V)) :=
      (conormalChartCoefficient f i).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (sectionRing Y (op U)) (sectionRing X (op V)) :=
      IsScalarTower.of_algebraMap_eq (fun z => (conormalChartCoefficient f i).commutes z |>.symm)
    (K d q).map (homOfLE i).op
      ((conormalKernelPresheafToPushforward c d f g h q).app (op U)
        (conormalKernelSectionEquiv Y c q (op U) t hI ht w)) =
    conormalKernelSectionEquiv X d q (op V) (conormalChartCoefficient f i t) hJ hs
      (logNumeratorRestriction (K := ℂ) (B := sectionRing X (op V)) q t w) := by
  let A := sectionRing Y (op U)
  let B := sectionRing X (op V)
  let u := conormalChartCoefficient f i
  let : Algebra A B := u.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => u.commutes z |>.symm)
  let W := op (f.left ⁻¹ᵁ U)
  let s : W ⟶ op V := (homOfLE i).op
  let a : conormalIdeal Y c (op U) := ⟨t, hI.symm ▸ Ideal.subset_span (Set.mem_singleton t)⟩
  let b : conormalIdeal X d W :=
    ⟨sectionPullback f U t, conormalIdeal_pullback c d f g h U a.property⟩
  let v := formsMap (CommAlgCat.ofHom (sectionPullback f U)) q w.val
  apply conormalPresheafKernel_inclusion_injective X d q (op V)
  rw [conormalKernelSectionEquiv_inclusion, principalConormalTensorFrame_apply]
  let z := conormalKernelSectionEquiv Y c q (op U) t hI ht w
  let Q := conormalKernelPresheafToPushforward c d f g h q
  let j := kernel.ι (conormalWedgePresheaf X d q)
  let j₀ := kernel.ι (conormalWedgePresheaf Y c q)
  have hQ := congrArg (fun F => F.app (op U) z)
    (conormalKernelPresheafToPushforward_inclusion c d f g h q)
  change j.app W (Q.app (op U) z) =
    (conormalTensorPresheafToPushforward c d f g h q).app (op U) (j₀.app (op U) z) at hQ
  have hz : j₀.app (op U) z = a ⊗ₜ[A] w.val := by
    dsimp only [z, j₀]
    rw [conormalKernelSectionEquiv_inclusion, principalConormalTensorFrame_apply]
    rfl
  rw [hz, conormalTensorPresheafToPushforward_app_tmul] at hQ
  have hn := PresheafOfModules.naturality_apply j s (Q.app (op U) z)
  change j.app (op V) ((K d q).map s (Q.app (op U) z)) =
    (T d q).map s (j.app W (Q.app (op U) z)) at hn
  have hr : (T d q).map s (b ⊗ₜ[sectionRing X W] v) =
      (⟨u t, hJ.symm ▸ Ideal.subset_span (Set.mem_singleton (u t))⟩ : conormalIdeal X d (op V)) ⊗ₜ[B]
        (coefficientExteriorMap ℂ A B q w.val) := by
    let b' : conormalIdeal X d (op V) := (conormalIdealPresheaf X d).map s b
    let v' : exteriorForms X q (op V) := (exteriorModulePresheaf X q).map s v
    change b' ⊗ₜ[B] v' = _
    apply congrArg₂ (TensorProduct.tmul B)
    · apply Subtype.ext
      rfl
    · change formsMap ((sectionAlgebraFunctor X).map s) q (formsMap
        (CommAlgCat.ofHom (sectionPullback f U)) q w.val) = _
      rw [← formsMap_comp]
      rfl
  exact hn.trans ((congrArg ((T d q).map s) hQ).trans hr)

#print axioms conormalKernelPresheafToPushforward_frame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
