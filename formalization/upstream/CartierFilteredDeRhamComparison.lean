import MumfordUpstream.CartierRegularNumeratorInclusion
import MumfordUpstream.AdditiveBrutalMap
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
import OAI.Algebra.Homology.MapExtend

/-! The algebraic filtered de Rham complex maps to the actual
filtered logarithmic complex of a Cartier divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev W (U : AffineLogDifferentialChart Z I) := U.U.1
private abbrev B := Opens.IsBasis (Set.range (W (Z := Z) (I := I)))
/-- Forget the complex scalar action on the original de Rham sheaf. -/
abbrev complexDeRhamSheafForget (Z : Over complexBase) := sheafCompose (Opens.grothendieckTopology Z.left)
  (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
instance complexDeRhamSheafForget_additive (Z : Over complexBase) : (complexDeRhamSheafForget Z).Additive where
  map_add := by intros; rfl
private abbrev F := complexDeRhamSheafForget Z
private abbrev S := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev C := algebraicDeRhamSheafComplex Z
private abbrev e (q : ℕ) := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Z q

/-- The map from the actual algebraic de Rham sheaf complex
has the ordinary numerator inclusion as its graded component. -/
def cartierLogFromAlgebraicDeRham (h : H (I := I)) (hB : B (I := I)) :
    ((F (Z := Z)).mapHomologicalComplex (.up ℕ)).obj (C (Z := Z)) ⟶
      cartierLogSheafComplex h hB where
  f q := (e (Z := Z) q).inv ≫ (S (Z := Z)).map (cartierRegularNumeratorInclusion h hB q)
  comm' q n hn := by
    change q+1 = n at hn
    subst n
    have hd : (cartierLogSheafComplex h hB).d q (q+1) = cartierLogDifferentialOnBasis h q hB := by
      unfold cartierLogSheafComplex
      exact CochainComplex.of_d
        (fun j => (S (Z := Z)).obj (cartierLogModule Z I.subschemeι j h))
        (fun j => cartierLogDifferentialOnBasis h j hB) q
    rw [Functor.mapHomologicalComplex_obj_d, hd]
    have hs := congrArg ((e (Z := Z) q).inv ≫ ·) (cartierRegularNumeratorInclusion_comm h hB q)
    unfold ordinaryExteriorDifferential at hs
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hs ⊢
    exact hs.symm

/-- Degree truncation on both sides is the literal filtration
appearing in the algebraic filtered Betti comparison. -/
def cartierLogFromAlgebraicTruncation (h : H (I := I)) (hB : B (I := I)) (r : ℤ) :
    ((F (Z := Z)).mapHomologicalComplex (.up ℤ)).obj (algebraicTruncationComplexInt Z r) ⟶
      (HodgeFiltration.brutal (cartierLogSheafComplex h hB) r).extend (ComplexShape.embeddingUpIntGE 0) :=
  (mapExtendCanonicalIso (F (Z := Z)) (HodgeFiltration.brutal (C (Z := Z)) r)
    (ComplexShape.embeddingUpIntGE 0)).hom ≫
    extendMap (additiveBrutalMap (F (Z := Z)) (C (Z := Z)) _ (cartierLogFromAlgebraicDeRham h hB) r)
      (ComplexShape.embeddingUpIntGE 0)

private abbrev emb := ComplexShape.embeddingUpIntGE 0

/-- In every retained degree, including three and four for F³,
the comparison is exactly the ordinary logarithmic numerator map. -/
theorem cartierLogFromAlgebraicTruncation_f_retained (h : H (I := I)) (hB : B (I := I)) (r : ℤ)
    (q : ℕ) (hq : r ≤ (q : ℤ)) :
    let K := HodgeFiltration.brutal (C (Z := Z)) r
    let T := cartierLogSheafComplex h hB
    let L := HodgeFiltration.brutal T r
    let hi : emb.f q = (q : ℤ) := by simp [emb,ComplexShape.embeddingUpIntGE]
    (cartierLogFromAlgebraicTruncation h hB r).f (q : ℤ) ≫ (L.extendXIso emb hi).hom =
      (F (Z := Z)).map (K.extendXIso emb hi).hom ≫
      (F (Z := Z)).map (eqToHom (show K.X q = (C (Z := Z)).X q by simp
        [K,HodgeFiltration.brutal,HodgeFiltration.term,hq])) ≫
      (e (Z := Z) q).inv ≫ (S (Z := Z)).map (cartierRegularNumeratorInclusion h hB q) ≫
      eqToHom (show T.X q = L.X q by simp [L,HodgeFiltration.brutal,HodgeFiltration.term,hq]) := by
  intro K T L hi
  dsimp only [K,T,L]
  simp only [cartierLogFromAlgebraicTruncation, HomologicalComplex.comp_f,
    mapExtendCanonicalIso_hom_f _ _ _ hi, extendMap_f _ _ hi, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [additiveBrutalMap_f_retained _ _ _ _ _ _ hq]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

#print axioms cartierLogFromAlgebraicDeRham
#print axioms cartierLogFromAlgebraicTruncation
#print axioms cartierLogFromAlgebraicTruncation_f_retained

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
