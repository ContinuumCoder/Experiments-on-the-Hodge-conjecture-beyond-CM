import MumfordUpstream.AlgebraicConormalKernelChangeEquation

/-! A natural section of the actual Cartier logarithmic module, using
the conormal kernel and two sections of the sheaf dual of the ideal. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance logTwistedSectionsMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private theorem tensorSection_leftSmul {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (a : Γ(X, U)) (x : Γ(M, U)) (y : Γ(N, U)) :
    TensorSections.tensorSection M N U (a • x) y = a • TensorSections.tensorSection M N U x y := by
  unfold TensorSections.tensorSection
  let P := M.val ⊗ N.val
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let e := TensorSections.monoidalTensorObjIso M N
  let S := X.sheaf.obj.obj (op U)
  let a₀ : S := a
  let x₀ : M.val.obj (op U) := x
  let y₀ : N.val.obj (op U) := y
  change e.inv.val.app (op U) ((adj.unit.app P).app (op U) ((a₀ • x₀) ⊗ₜ[S] y₀)) =
    a₀ • e.inv.val.app (op U) ((adj.unit.app P).app (op U) (x₀ ⊗ₜ[S] y₀))
  rw [← TensorProduct.smul_tmul', map_smul, map_smul]

private theorem tensorSection_rightSmul {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (a : Γ(X, U)) (x : Γ(M, U)) (y : Γ(N, U)) :
    TensorSections.tensorSection M N U x (a • y) = a • TensorSections.tensorSection M N U x y :=
  (TensorSections.tensorSection_smul M N U a x y).symm.trans (tensorSection_leftSmul M N U a x y)

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left)

local instance logTwistedSectionComplex (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

private abbrev R (U : Z.left.Opensᵒᵖ) := sectionRing Z U
private abbrev K (q : ℕ) := kernel (conormalWedgePresheaf Z c q)
private abbrev P := poleLine Z c
private abbrev F := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
private abbrev adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)

/-- The section of the actual Cartier log module from the native
conormal numerator and an inverse frame of the actual ideal sheaf. -/
def cartierLogTwistedSection (q : ℕ) (U : Z.left.Opensᵒᵖ) (t : R Z U)
    (hI : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : (P Z c).val.obj U) (w : logNumeratorLattice (K := ℂ) q t) :
    (cartierLogModule Z c q h).val.obj U :=
  let e := cartierLogModuleIsoTwistedSheafifiedKernel Z c q h
  let x := ((adj Z).unit.app (K Z c q)).app U (conormalKernelSectionEquiv Z c q U t hI ht w)
  e.inv.val.app U (TensorSections.tensorSection _ _ U.unop x
    (TensorSections.tensorSection (P Z c) (P Z c) U.unop p p))

/-- At the level of the actual Cartier logarithmic sheaf, transition
of the dual frame cancels the change of the numerator and equation. -/
theorem cartierLogTwistedSection_changeEquation (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : R Z U) (u : (R Z U)ˣ)
    (hI : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (hI' : conormalIdeal Z c U = Ideal.span {(u : R Z U) * t})
    (ht' : IsRegular ((u : R Z U) * t))
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : (P Z c).val.obj U) (w : logNumeratorLattice (K := ℂ) q t) :
    cartierLogTwistedSection Z c q U ((u : R Z U) * t) hI' ht' h
      ((u⁻¹ : (R Z U)ˣ).val • p) (changeNumeratorEquation q t u w) =
    cartierLogTwistedSection Z c q U t hI ht h p w := by
  unfold cartierLogTwistedSection
  dsimp only
  rw [conormalKernelSectionEquiv_changeEquation Z c q U t u hI ht hI' ht' w, map_smul]
  apply congrArg ((cartierLogModuleIsoTwistedSheafifiedKernel Z c q h).inv.val.app U)
  let M : Z.left.Modules := (F Z).obj (K Z c q)
  let N : Z.left.Modules := P Z c
  let N₂ : Z.left.Modules := N ⊗ N
  let x : Γ(M, U.unop) :=
    ((adj Z).unit.app (K Z c q)).app U (conormalKernelSectionEquiv Z c q U t hI ht w)
  let a : Γ(Z.left, U.unop) := (u : R Z U)
  let b : Γ(Z.left, U.unop) := (u⁻¹ : (R Z U)ˣ).val
  let p₀ : Γ(N, U.unop) := p
  let z := TensorSections.tensorSection N N U.unop p₀ p₀
  change TensorSections.tensorSection M N₂ U.unop (a^2 • x)
    (TensorSections.tensorSection N N U.unop (b • p₀) (b • p₀)) =
    TensorSections.tensorSection M N₂ U.unop x z
  have hz : TensorSections.tensorSection N N U.unop (b • p₀) (b • p₀) = (b*b) • z :=
    (tensorSection_leftSmul N N U.unop b p₀ (b • p₀)).trans
      ((congrArg (b • ·) (tensorSection_rightSmul N N U.unop b p₀ p₀)).trans (smul_smul b b z))
  have h₁ : a^2 * (b*b) = 1 := by
    change (u : R Z U)^2 * ((u⁻¹ : (R Z U)ˣ).val * (u⁻¹ : (R Z U)ˣ).val) = 1
    rw [← pow_two, ← mul_pow, Units.mul_inv, one_pow]
  rw [hz, tensorSection_leftSmul M N₂ U.unop (a^2) x ((b*b) • z),
    tensorSection_rightSmul M N₂ U.unop (b*b) x z, smul_smul, h₁, one_smul]

/-- In a fixed pole frame the section of the actual Cartier log
sheaf commutes with restriction to a smaller open of the same scheme. -/
theorem cartierLogTwistedSection_restrict (q : ℕ) {U V : Z.left.Opens}
    (hf : V ≤ U) (t : R Z (op U))
    (hI : conormalIdeal Z c (op U) = Ideal.span {t}) (ht : IsRegular t)
    (hV : conormalIdeal Z c (op V) = Ideal.span
      {sectionRestriction Z (homOfLE hf).op t})
    (htV : IsRegular (sectionRestriction Z (homOfLE hf).op t))
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : (P Z c).val.obj (op U)) (w : logNumeratorLattice (K := ℂ) q t) :
    let f := (homOfLE hf).op
    letI : Algebra (R Z (op U)) (R Z (op V)) := (sectionRestriction Z f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R Z (op U)) (R Z (op V)) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
    (cartierLogModule Z c q h).val.map f (cartierLogTwistedSection Z c q (op U) t hI ht h p w) =
    cartierLogTwistedSection Z c q (op V) (sectionRestriction Z f t) hV htV h
      ((P Z c).val.map f p) (logNumeratorRestriction (K := ℂ) (B := R Z (op V)) q t w) := by
  dsimp only
  let f := (homOfLE hf).op
  let : Algebra (R Z (op U)) (R Z (op V)) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z (op U)) (R Z (op V)) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let e := cartierLogModuleIsoTwistedSheafifiedKernel Z c q h
  let M : Z.left.Modules := (F Z).obj (K Z c q)
  let N : Z.left.Modules := P Z c
  let N₂ : Z.left.Modules := N ⊗ N
  let v := conormalKernelSectionEquiv Z c q (op U) t hI ht w
  let u := ((adj Z).unit.app (K Z c q)).app (op U) v
  let s := TensorSections.tensorSection M N₂ U u
      (TensorSections.tensorSection N N U p p)
  unfold cartierLogTwistedSection
  dsimp only
  have h₁ := PresheafOfModules.naturality_apply e.inv.val f s
  change (cartierLogModule Z c q h).val.map f (e.inv.val.app (op U) s) = _
  rw [← h₁]
  apply congrArg (e.inv.val.app (op V))
  change (M ⊗ N₂).val.map f s = _
  unfold s
  rw [TensorSections.tensorSection_restrict M N₂ hf, TensorSections.tensorSection_restrict N N hf]
  apply congrArg (fun x => TensorSections.tensorSection M N₂ V x
    (TensorSections.tensorSection N N V (N.val.map f p) (N.val.map f p)))
  have hn := PresheafOfModules.naturality_apply ((adj Z).unit.app (K Z c q)) f v
  change M.val.map f u = _
  refine hn.symm.trans ?_
  exact congrArg (((adj Z).unit.app (K Z c q)).app (op V))
    (conormalKernelSectionEquiv_restrict Z c q f t hI ht hV htV w)

#print axioms cartierLogTwistedSection
#print axioms cartierLogTwistedSection_changeEquation
#print axioms cartierLogTwistedSection_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
