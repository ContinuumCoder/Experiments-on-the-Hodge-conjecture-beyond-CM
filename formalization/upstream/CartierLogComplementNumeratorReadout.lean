import MumfordUpstream.CartierLogAffineFraction
import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.AlgebraicExteriorOpenPushforward

/-! The actual direct-image realization of a Cartier log numerator
on a smaller affine complementary open is its ordinary fraction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {Y Z : Over complexBase} (j : Z ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [QuasiCompact i]
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev R (U : Y.left.Opens) := sectionRing Y (op U)
private abbrev Ω (q : ℕ) := exteriorModuleSheaf Z q
private abbrev P := Scheme.Modules.pushforward j.left
private abbrev c (q : ℕ) := cartierLogAlgebraicComplementMap j i q hI h

local instance numeratorComplementScalar (U : Y.left.Opens) : Algebra ℂ (R U) :=
  specSectionScalarAlgebra Y.hom U

theorem cartierLogAlgebraicComplementMap_local_fraction (q : ℕ)
    (U V : Y.left.affineOpens) (hVU : V.1 ≤ U.1)
    (t : R U.1) (ht : IsRegular t)
    (hT : conormalIdeal Y i (op U.1) = Ideal.span {t})
    (hV : conormalIdeal Y i (op V.1) = ⊤)
    (u : (R V.1)ˣ) (hu : sectionRestriction Y (homOfLE hVU).op t = u)
    (w : logNumeratorLattice (K := ℂ) q t) :
    let f := (homOfLE hVU).op
    letI : Algebra (R U.1) (R V.1) := (sectionRestriction Y f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R U.1) (R V.1) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Y f).commutes x).symm)
    let a : exteriorForms Y q (op V.1) := ((u⁻¹ : (R V.1)ˣ) : R V.1) •
      (logNumeratorRestriction (K := ℂ) (B := R V.1) q t w).val
    ((P j).obj (Ω (Z := Z) q)).val.map f
      ((c j i hI h q).val.app (op U.1)
        (cartierLogAffineSectionFromNumerator Y i q U t hT ht hI w)) =
      (exteriorModuleSheafToPushforward j q).val.app (op V.1)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)).unit.app
          (exteriorModulePresheaf Y q)).app (op V.1) a) := by
  dsimp only
  let f := (homOfLE hVU).op
  let : Algebra (R U.1) (R V.1) := (sectionRestriction Y f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U.1) (R V.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Y f).commutes x).symm)
  let a : exteriorForms Y q (op V.1) :=
    ((u⁻¹ : (R V.1)ˣ) : R V.1) • (logNumeratorRestriction (K := ℂ) (B := R V.1) q t w).val
  let v := ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)).unit.app
    (exteriorModulePresheaf Y q)).app (op V.1) a
  let m := c j i hI h q
  let s := cartierLogAffineSectionFromNumerator Y i q U t hT ht hI w
  let η := regularToCartierLogModule Y i q hI
  have hFrac := cartierLogAffineSectionFromNumerator_fraction Y i q U V hVU t ht hT hV u hu hI w
  have hReg : η ≫ m = exteriorModuleSheafToPushforward j q :=
    (cartierLogAlgebraicComplementMap_comp_regular j i q hI h).trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct j q)
  change ((P j).obj (Ω (Z := Z) q)).val.map f (m.val.app (op U.1) s) = _
  rw [← PresheafOfModules.naturality_apply m.val f s]
  change ((cartierLogModule Y i q hI).val.map f s) = η.val.app (op V.1) v at hFrac
  rw [hFrac]
  exact congrArg (fun k => k.val.app (op V.1) v) hReg

#print axioms cartierLogAlgebraicComplementMap_local_fraction

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
