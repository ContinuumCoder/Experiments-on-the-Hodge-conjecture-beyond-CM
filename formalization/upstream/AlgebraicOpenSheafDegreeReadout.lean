import MumfordUpstream.AlgebraicOpenPresheafDegreeReadout

/-! The same degree readout after sheafification, using the actual
ordinary pullback as the adjoint of the presheaf map. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev T (X : Over complexBase) := Opens.grothendieckTopology X.left
private abbrev C := ModuleCat.{0} ℂ
private abbrev A (X : Over complexBase) := presheafToSheaf (T X) C
private abbrev U (X : Over complexBase) := sheafToPresheaf (T X) C
private abbrev η (X : Over complexBase) := (sheafificationAdjunction (T X) C).unit
private abbrev P (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafComplex X
private abbrev Z (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafComplexInt X
private abbrev d (X : Over complexBase) (q : ℕ) := algebraicPresheafIntDegreeRead X q

def algebraicSheafIntDegreeRead (X : Over complexBase) (q : ℕ) :
    (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X (q : ℤ) ≅
      (Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X q :=
  (A X).mapIso (d X q)

variable {X Y : Over complexBase} (f : X ⟶ Y)

private abbrev R := Sheaf.CochainPullback.directImagePresheaf f
private abbrev Psh := Algebraic.Sheaves.directImage f
private abbrev a := OpenForms.deRhamSheafDirectImageInt f
private abbrev b := Sheaf.CochainPullback.deRhamSheafDirectImage f
private abbrev m := OpenForms.presheafComplexPullbackInt f
private abbrev n := Sheaf.CochainPullback.presheafComplexPullback f

private theorem algebraicOpenSheafIntOnPresheaf (q : ℕ) :
    (η Y).app ((Z Y).X (q : ℤ)) ≫ (U Y).map ((a f).f (q : ℤ)) =
    (m f).f (q : ℤ) ≫ (R f).map ((η X).app ((Z X).X (q : ℤ))) := by
  let adj := OpenForms.sheafificationComplexAdjunctionInt Y
  let b := OpenForms.presheafToDirectImageSheafComplexInt f
  have h : (adj.homEquiv _ _) (a f) = b := (adj.homEquiv _ _).apply_symm_apply b
  exact congrArg (fun v => v.f (q : ℤ)) ((adj.homEquiv_unit _ _ (a f)).symm.trans h)

private theorem algebraicOpenSheafNatOnPresheaf (q : ℕ) :
    (η Y).app ((P Y).X q) ≫ (U Y).map ((b f).f q) =
    (n f).f q ≫ (R f).map ((η X).app ((P X).X q)) := by
  let adj := Sheaf.CochainPullback.sheafificationComplexAdjunction Y
  let b' := Sheaf.CochainPullback.presheafToDirectImageSheafComplex f
  have h : (adj.homEquiv _ _) (b f) = b' := (adj.homEquiv _ _).apply_symm_apply b'
  exact congrArg (fun v => v.f q) ((adj.homEquiv_unit _ _ (b f)).symm.trans h)

theorem algebraicOpenSheafPullbackInt_term_read (q : ℕ) :
    (a f).f (q : ℤ) ≫ (Psh f).map (algebraicSheafIntDegreeRead X q).hom =
    (algebraicSheafIntDegreeRead Y q).hom ≫ (b f).f q := by
  let e := (d X q).hom
  let c := (d Y q).hom
  let g := (A X).map e
  let h := (A Y).map c
  let η₀ := (η Y).app ((Z Y).X (q : ℤ))
  let η₁ := (η Y).app ((P Y).X q)
  let ε₀ := (η X).app ((Z X).X (q : ℤ))
  let ε₁ := (η X).app ((P X).X q)
  let w := (a f).f (q : ℤ)
  let z := (b f).f q
  let k := (m f).f (q : ℤ)
  let l := (n f).f q
  let F := R f
  let G := U Y
  let H := U X
  let adj := sheafificationAdjunction (T Y) C
  have hnat : η₀ ≫ G.map h = c ≫ η₁ := ((η Y).naturality c).symm
  have hn : ε₀ ≫ H.map g = e ≫ ε₁ := ((η X).naturality e).symm
  have h₀ : η₀ ≫ G.map w = k ≫ F.map ε₀ := algebraicOpenSheafIntOnPresheaf f q
  have h₁ : η₁ ≫ G.map z = l ≫ F.map ε₁ := algebraicOpenSheafNatOnPresheaf f q
  have hread : k ≫ F.map e = c ≫ l := algebraicOpenPresheafPullbackInt_term_read f q
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit,adj.homEquiv_unit]
  change η₀ ≫ G.map (w ≫ (Psh f).map g) = η₀ ≫ G.map (h ≫ z)
  rw [G.map_comp,G.map_comp]
  change η₀ ≫ G.map w ≫ F.map (H.map g) = η₀ ≫ G.map h ≫ G.map z
  rw [← Category.assoc η₀ (G.map w),h₀,← Category.assoc η₀ (G.map h),hnat,
    Category.assoc,← F.map_comp,hn,F.map_comp,← Category.assoc k (F.map e),hread,Category.assoc]
  exact (congrArg (c ≫ ·) h₁.symm).trans (Category.assoc c η₁ (G.map z)).symm

#print axioms algebraicOpenSheafPullbackInt_term_read

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen
