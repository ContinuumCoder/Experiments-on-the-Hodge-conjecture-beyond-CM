import MumfordUpstream.AlgebraicTruncationRetainedTerms
import MumfordUpstream.CartierFilteredFirstTwoTerms

/-! Read the actual retained ordinary-to-log comparison in a common
exterior coefficient, before taking any derived functor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev B := Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1))
private abbrev F := complexDeRhamSheafForget Z
private abbrev S := SheafOfModules.toSheaf Z.left.ringCatSheaf

theorem cartierLogFromAlgebraicTruncation_retained_read (h : H (I := I)) (hB : B (Z := Z) (I := I))
    (r q : ℕ) (hq : r ≤ q) :
    (cartierLogFromAlgebraicTruncation h hB (r : ℤ)).f (q : ℤ) ≫
      (cartierLogFilteredRetainedTermIso h hB r q hq).hom =
    F.map (algebraicTruncationRetainedIso Z r q hq).hom ≫
      (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Z q).inv ≫
      S.map (cartierRegularNumeratorInclusion h hB q) := by
  have hq' : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  let K := HodgeFiltration.brutal (algebraicDeRhamSheafComplex Z) (r : ℤ)
  let T := cartierLogSheafComplex h hB
  let L := HodgeFiltration.brutal T (r : ℤ)
  let E := ComplexShape.embeddingUpIntGE 0
  let hi : E.f q = (q : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]
  let e := BrutalComplexMap.Hodge.brutalRetainedTermIso T (r : ℤ) q hq'
  let s := (L.extendXIso E hi).hom
  let g := (cartierLogFromAlgebraicTruncation h hB (r : ℤ)).f (q : ℤ)
  let m := F.map (K.extendXIso E hi).hom
  let p : K.X q = (algebraicDeRhamSheafComplex Z).X q := by
    simp [K,HodgeFiltration.brutal,HodgeFiltration.term,hq']
  let n := F.map (eqToHom p)
  let u := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Z q).inv
  let v := S.map (cartierRegularNumeratorInclusion h hB q)
  have he : e.inv = eqToHom (show T.X q = L.X q by simp [L,HodgeFiltration.brutal,HodgeFiltration.term,hq']) := rfl
  have hg : g ≫ s = m ≫ n ≫ u ≫ v ≫ e.inv := by
    exact (cartierLogFromAlgebraicTruncation_f_retained h hB (r : ℤ) q hq').trans (by rw [he])
  change g ≫ (s ≫ e.hom) = F.map (algebraicTruncationRetainedIso Z r q hq).hom ≫ u ≫ v
  rw [← Category.assoc g s,hg]
  simp only [Category.assoc,e.inv_hom_id,Category.comp_id]
  change m ≫ n ≫ u ≫ v = F.map ((K.extendXIso E hi).hom ≫ eqToHom p) ≫ u ≫ v
  exact (Category.assoc m n (u ≫ v)).symm.trans
    (congrArg (· ≫ u ≫ v) (F.map_comp (K.extendXIso E hi).hom (eqToHom p)).symm)

#print axioms cartierLogFromAlgebraicTruncation_retained_read

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

