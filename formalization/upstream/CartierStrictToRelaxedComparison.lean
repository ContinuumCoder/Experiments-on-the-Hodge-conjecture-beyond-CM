import MumfordUpstream.CartierStrictToRelaxedSheaf
import MumfordUpstream.CartierRelaxedDifferentialSheaf

/-! The strict logarithmic differential maps to the global
simple-to-double relaxed differential on actual sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance relaxedComparisonMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData}

attribute [local instance] sectionAlgebra
attribute [local instance] CartierCrossingSectionChart.finiteIndex
attribute [local instance] CartierCrossingSectionChart.orderIndex

private abbrev H (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Y.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Y I.subschemeι q hI
private abbrev C := CartierRelaxedSectionChart Y i E
private abbrev B := Opens.IsBasis (Set.range (fun U : C (i := i) (E := E) => U.U.1))
private abbrev F := SheafOfModules.toSheaf Y.left.ringCatSheaf

theorem CartierRelaxedSectionChart.additional_isBasis (hB : B (i := i) (E := E)) :
    Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)) := by
  change Opens.IsBasis (Set.range (fun U : C (i := i) (E := E) => U.U.1)) at hB
  rw [Opens.isBasis_iff_nbhd] at hB ⊢
  intro W x hx
  obtain ⟨U,⟨c,rfl⟩,hc,hU⟩ := hB hx
  exact ⟨c.U.1,⟨c.additional,rfl⟩,hc,hU⟩

theorem CartierRelaxedSectionChart.total_isBasis (hB : B (i := i) (E := E)) :
    Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Y (i.ker*E) => U.U.1)) := by
  change Opens.IsBasis (Set.range (fun U : C (i := i) (E := E) => U.U.1)) at hB
  rw [Opens.isBasis_iff_nbhd] at hB ⊢
  intro W x hx
  obtain ⟨U,⟨c,rfl⟩,hc,hU⟩ := hB hx
  exact ⟨c.U.1,⟨c.additional.total,rfl⟩,hc,hU⟩

/-- The global comparison in degrees four and five respects the
native exterior differential and the relaxed pole differential. -/
theorem strictLogToRelaxed_comm (hE : H E) (hT : H (i.ker*E))
    (hB : B (i := i) (E := E)) :
    (F (Y := Y)).map (strictLogToRelaxedFour hE hT hB) ≫
        cartierRelaxedDifferential hE 4 (CartierRelaxedSectionChart.additional_isBasis hB) =
      cartierLogDifferentialOnBasis hT 4 (CartierRelaxedSectionChart.total_isBasis hB) ≫
        (F (Y := Y)).map (strictLogToRelaxedFive hE hT hB) := by
  let S := (F (Y := Y)).obj (L (i.ker*E) hT 4)
  let T := (F (Y := Y)).obj (relaxedDoubleModule (G := i.ker) hE 5)
  let hA := CartierRelaxedSectionChart.additional_isBasis hB
  let hL := CartierRelaxedSectionChart.total_isBasis hB
  let f := strictLogToRelaxedFour hE hT hB
  let g := strictLogToRelaxedFive hE hT hB
  let d := cartierLogDifferentialOnBasis hT 4 hL
  let δ := cartierRelaxedDifferential hE 4 hA
  apply (sheafToPresheaf _ _).map_injective
  apply TopCat.Sheaf.hom_ext S.obj T hB
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨w,rfl⟩ := (U.additional.total.sections hT 4).surjective x
  change δ.hom.app (op U.U.1) (f.val.app (op U.U.1) (U.additional.total.sections hT 4 w)) =
    g.val.app (op U.U.1) (d.hom.app (op U.U.1) (U.additional.total.sections hT 4 w))
  rw [strictLogToRelaxedFour_app]
  dsimp only [δ,d]
  rw [cartierRelaxedDifferential_app hE 4 hA U.additional,
    cartierLogDifferentialOnBasis_app hT 4 hL U.additional.total,
    strictLogToRelaxedFive_app hE hT hB U]
  apply congrArg (U.additional.relaxedDoubleSections hE 5)
  have hFrame := nativeLogDifferential_basis_independent U.additional.total.frame U.additional.base.frame
    4 (U.additional.g*U.additional.t) (U.additional.g_regular.mul U.additional.t_regular) w
  rw [hFrame]
  exact strictLogToRelaxed_differential U.additional.base.frame 4 U.additional.g U.additional.t
    U.additional.g_regular U.additional.t_regular U.boundaryRegularOnStrict U.normalRegularOnBoundary w

#print axioms strictLogToRelaxed_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
