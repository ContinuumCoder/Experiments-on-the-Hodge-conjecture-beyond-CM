import MumfordUpstream.CartierFilteredDeRhamComparison

/-! The retained terms of the integer-indexed comparison retain
the local isomorphism of logarithmic and ordinary forms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev B := Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1))
private abbrev S := SheafOfModules.toSheaf Z.left.ringCatSheaf

/-- In a retained degree, a functor sends the filtered comparison
to an isomorphism whenever it does so for the local coefficient inclusion. -/
theorem map_cartierLogFromAlgebraicTruncation_f_isIso {D : Type*} [Category D]
    (R : TopCat.Sheaf AddCommGrpCat.{0} Z.left ⥤ D) (h : H (I := I)) (hB : B (I := I))
    (r : ℤ) (q : ℕ) (hq : r ≤ (q : ℤ))
    (hIso : IsIso (R.map ((S (Z := Z)).map (cartierRegularNumeratorInclusion h hB q)))) :
    IsIso (R.map ((cartierLogFromAlgebraicTruncation h hB r).f (q : ℤ))) := by
  let L := HodgeFiltration.brutal (cartierLogSheafComplex h hB) r
  let b := ComplexShape.embeddingUpIntGE 0
  let hi : b.f q = (q : ℤ) := by simp [b,ComplexShape.embeddingUpIntGE]
  let c := cartierLogFromAlgebraicTruncation h hB r
  let k := R.map (L.extendXIso b hi).hom
  let a := R.map (c.f (q : ℤ))
  have e := congrArg R.map (cartierLogFromAlgebraicTruncation_f_retained h hB r q hq)
  simp only [Functor.map_comp] at e
  have hcomp : IsIso (a ≫ k) := by
    change IsIso (R.map (c.f (q : ℤ)) ≫ R.map (L.extendXIso b hi).hom)
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right a k

#print axioms map_cartierLogFromAlgebraicTruncation_f_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
