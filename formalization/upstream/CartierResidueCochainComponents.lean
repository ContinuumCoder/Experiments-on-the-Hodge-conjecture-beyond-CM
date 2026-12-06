import MumfordUpstream.CartierResidueCochain

/-! In the two-term placement, the actual residue map reads as the
Cartier residue in each retained coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData}

private abbrev H {Z : Scheme.{0}} (I : Z.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev A := AddCommGrpCat.{0}
private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev P := TopCat.Sheaf.pushforward A i.base
private abbrev F := SheafOfModules.toSheaf Y.left.ringCatSheaf

variable (hT : H (i.ker*E)) (hD : H (E.comap i)) (q : ℕ)
  (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : H E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (hExc : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y E => V.U.1)))
  (hCross : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y (i.ker*E) => V.U.1)))
  (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (X (i := i)) (E.comap i) => V.U.1)))

private abbrev S := cartierResidueTwoTermSequence hT hD q hBasis hE hAdditional hExc hCross hStrict
private abbrev d := cartierLogDifferentialOnBasis hT (q+1) hCross
private abbrev e := -(P (i := i)).map
  (cartierLogDifferentialOnBasis (Z := X (i := i)) (I := E.comap i) hD q hStrict)
private abbrev R (k : ℕ) := (F (Y := Y)).map (cartierResidueSheafMap hT hD k hBasis)

theorem cartierResidueTwoTermSequence_g_previous (n : ℤ) :
    ((S hT hD q hBasis hE hAdditional hExc hCross hStrict n).g.hom.f (n-1)) ≫
      (twoTermPreviousTermIso (e hD q hStrict) n).hom =
    (twoTermPreviousTermIso (d hT q hCross) n).hom ≫ R hT hD hBasis q := by
  exact twoTermHom_previous (R hT hD hBasis q) (R hT hD hBasis (q+1))
    (cartierResidueSheafMap_comm hT hD q hBasis hCross hStrict).symm n

theorem cartierResidueTwoTermSequence_g_last (n : ℤ) :
    ((S hT hD q hBasis hE hAdditional hExc hCross hStrict n).g.hom.f n) ≫
      (twoTermLastTermIso (e hD q hStrict) n).hom =
    (twoTermLastTermIso (d hT q hCross) n).hom ≫ R hT hD hBasis (q+1) := by
  exact twoTermHom_last (R hT hD hBasis q) (R hT hD hBasis (q+1))
    (cartierResidueSheafMap_comm hT hD q hBasis hCross hStrict).symm n

#print axioms cartierResidueTwoTermSequence_g_previous
#print axioms cartierResidueTwoTermSequence_g_last

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

