import MumfordUpstream.AlgebraicTransposeExtensionReadout

/-! The standard algebraic de Rham extension isomorphism has the same
ordinary coefficient readout as sheafifying the presheaf degree isomorphism. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev E := ComplexShape.embeddingUpIntGE 0
private theorem emb (q : ℕ) : E.f q = (q : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]

private abbrev C := ModuleCat.{0} ℂ
private abbrev T (X : Over complexBase) := Opens.grothendieckTopology X.left
private abbrev A (X : Over complexBase) := presheafToSheaf (T X) C
private abbrev Q (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafOfComplexes X
private abbrev D (X : Over complexBase) := Algebraic.Sheaves.algebraicDeRhamSheafComplex X

private theorem transposeAlgebraicHom_f (X : Over complexBase) (q : ℕ) :
    (Analytic.De.deRhamPresheafTransposeIso X).hom.f q = 𝟙 _ := rfl

private theorem transposeAlgebraicExtension_f_read (X : Over complexBase) (q : ℕ) :
    (Complex.Transpose.transposeExtendIso (Q X) E).hom.f (q : ℤ) ≫
      ((Complex.Transpose.transpose (Q X)).extendXIso E (emb q)).hom =
    (algebraicPresheafIntDegreeRead X q).hom := by
  apply NatTrans.ext
  funext U
  exact transposeExtendIso_component_read (Q X) E (emb q) U

private theorem transposedSheafRead {C S : Type*} [Category C] [Category S] (F : C ⥤ S)
    {A B D : C} {P Q : S} (a : A ⟶ B) (r : B ⟶ D)
    (b : F.obj B ⟶ P) (v : P ⟶ F.obj D) (c : P ⟶ Q) (w : Q ⟶ F.obj D)
    (hB : b ≫ v = F.map r) (hC : c ≫ w = v) :
    ((F.map a ≫ b) ≫ c) ≫ w = F.map (a ≫ r) := by
  simp only [Category.assoc]
  rw [hC,hB,← F.map_comp]

private theorem cancelExtendedIdentity {C : Type*} [Category C] {A B D : C}
    (v : A ≅ D) (w : B ≅ D) (u : D ⟶ D) (hu : u = 𝟙 D) :
    (v.hom ≫ u ≫ w.inv) ≫ w.hom = v.hom := by
  simp only [hu,Category.id_comp,Category.assoc,w.inv_hom_id,Category.comp_id]

theorem algebraicSheafIntExtensionIso_term_read (X : Over complexBase) (q : ℕ) :
    (Analytic.De.algebraicSheafIntExtensionIso X).hom.f (q : ℤ) ≫
      ((D X).extendXIso E (emb q)).hom =
    (algebraicSheafIntDegreeRead X q).hom := by
  let Y := Complex.Transpose.transpose (Q X)
  let a := Complex.Transpose.transposeExtendIso (Q X) E
  let b := Complex.Extension.mapExtendIso (A X) E Y
  let c := ((A X).mapHomologicalComplex (.up ℕ)).map (Analytic.De.deRhamPresheafTransposeIso X).hom
  let v := (((A X).mapHomologicalComplex (.up ℕ)).obj Y).extendXIso E (emb q)
  let w := (D X).extendXIso E (emb q)
  have hB : b.hom.f (q : ℤ) ≫ v.hom = (A X).map ((Y.extendXIso E (emb q)).hom) :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f (A X) E Y (emb q)
  have hC : c.f q = 𝟙 _ := by
    change (A X).map ((Analytic.De.deRhamPresheafTransposeIso X).hom.f q) = 𝟙 _
    exact (congrArg (A X).map (transposeAlgebraicHom_f X q)).trans ((A X).map_id _)
  have hD : (extendMap c E).f (q : ℤ) ≫ w.hom = v.hom := by
    exact (congrArg (· ≫ w.hom) (extendMap_f c E (emb q))).trans
      (cancelExtendedIdentity v w (c.f q) hC)
  change (((A X).map (a.hom.f (q : ℤ)) ≫ b.hom.f (q : ℤ)) ≫
    (extendMap c E).f (q : ℤ)) ≫ w.hom = _
  exact (transposedSheafRead (A X) (a.hom.f (q : ℤ)) ((Y.extendXIso E (emb q)).hom)
    (b.hom.f (q : ℤ)) v.hom ((extendMap c E).f (q : ℤ)) w.hom hB hD).trans
    (congrArg (A X).map (transposeAlgebraicExtension_f_read X q))

#print axioms algebraicSheafIntExtensionIso_term_read

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen

