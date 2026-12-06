import MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
import MumfordUpstream.CubicWitnessUniformHodgeIdeal
import MumfordUpstream.CubicWitnessRegularManifold

/-! The two analytic terms of the fourth Hodge filtration when the
zeroth Hodge ideal is the unit ideal and the first is a reduced
finite point ideal. The construction uses the actual pole presheaves
and the chosen comparison of the full holomorphic complexes. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.TwoTermHypercohomology
open MumfordUpstream.FilteredHolomorphicBettiRealization
open MumfordUpstream.SaitoAlgebraicBettiLocalization
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable (X : TopCat.{0}) (O : Opens X)
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

private abbrev M := ModuleCat.{0} ℂ
private abbrev Sh := TopCat.Sheaf M X
private abbrev PSh := (Opens X)ᵒᵖ ⥤ M
private abbrev sheafify := presheafToSheaf (Opens.grothendieckTopology X) M
private abbrev emb := ComplexShape.embeddingUpIntGE 0
private abbrev J := TopCat.Sheaf.pushforward M O.inclusion'

local instance pointIdealDerivedSheaves (Y : TopCat.{0}) :
    HasDerivedCategory.{1} (TopCat.Sheaf M Y) := HasDerivedCategory.standard _
local instance pointIdealDerivedModule : HasDerivedCategory.{1} M :=
  HasDerivedCategory.standard _
local instance pointIdealOpenDirectImageAdditive : (J X O).Additive where
  map_add := by intros; rfl

def meetWithComplement : Opens X ⥤ Opens X where
  obj W := W ⊓ O
  map h := homOfLE (inf_le_inf_right _ (leOfHom h))

private abbrev complementForms (p : ℕ) : PSh X :=
  (meetWithComplement X O).op ⋙ (Holomorphic.Presheaf.presheafComplex Model X).X p

def complementPresheafComplex :=
  Complex.Transpose.transpose
    ((meetWithComplement X O).op ⋙ Holomorphic.Presheaf.presheafOfComplexes Model X)

abbrev ambientFormsNat : CochainComplex (Sh X) ℕ :=
  ((sheafify X).mapHomologicalComplex (.up ℕ)).obj (complementPresheafComplex X O)

abbrev ambientForms : CochainComplex (Sh X) ℤ := (ambientFormsNat X O).extend emb

private abbrev ambientFormsAt (p : ℕ) :
    (ambientForms X O).X (p : ℤ) ≅ (ambientFormsNat X O).X p :=
  (ambientFormsNat X O).extendXIso emb (i := p) (i' := (p : ℤ)) (by simp)

/-- A presentation of the two terms of the meromorphic filtration.
The range conditions require all sections with the prescribed pole
behaviour, and injectivity identifies them as actual holomorphic
forms on every open complement. -/
structure PointIdealPoleTerms (A : DivisorAtlas X O) (S : Set X) where
  four : PSh X
  five : PSh X
  d : four ⟶ five
  inclFour : four ⟶ complementForms X O 4
  inclFive : five ⟶ complementForms X O 5
  differential : inclFour ≫ (complementPresheafComplex X O).d 4 5 = d ≫ inclFive
  injectiveFour (W : (Opens X)ᵒᵖ) : Function.Injective (inclFour.app W)
  injectiveFive (W : (Opens X)ᵒᵖ) : Function.Injective (inclFive.app W)
  rangeFour (W : (Opens X)ᵒᵖ) (form : (complementForms X O 4).obj W) :
    (∃ u : four.obj W, inclFour.app W u = form) ↔ PoleTest A 4 1 ∅ W.unop form
  rangeFive (W : (Opens X)ᵒᵖ) (form : (complementForms X O 5).obj W) :
    (∃ u : five.obj W, inclFive.app W u = form) ↔ PoleTest A 5 2 S W.unop form

variable {X O} {A : DivisorAtlas X O} {S : Set X}
  (K : PointIdealPoleTerms X O A S)

private def leftTerm : (sheafify X).obj K.four ⟶ (ambientForms X O).X 4 :=
  (sheafify X).map K.inclFour ≫ (ambientFormsAt X O 4).inv

private def rightTerm : (sheafify X).obj K.five ⟶ (ambientForms X O).X 5 :=
  (sheafify X).map K.inclFive ≫ (ambientFormsAt X O 5).inv

private theorem term_differential :
    leftTerm K ≫ (ambientForms X O).d 4 5 = (sheafify X).map K.d ≫ rightTerm K := by
  have h : (ambientForms X O).d 4 5 =
      (ambientFormsAt X O 4).hom ≫ (ambientFormsNat X O).d 4 5 ≫ (ambientFormsAt X O 5).inv :=
    (ambientFormsNat X O).extend_d_eq emb (i := (4 : ℕ)) (j := (5 : ℕ)) (by decide) (by decide)
  rw [leftTerm, rightTerm, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hD := congrArg (sheafify X).map K.differential
  change (sheafify X).map K.inclFour ≫
    (sheafify X).map ((complementPresheafComplex X O).d 4 5) ≫ (ambientFormsAt X O 5).inv =
      (sheafify X).map K.d ≫ (sheafify X).map K.inclFive ≫ (ambientFormsAt X O 5).inv
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun f => f ≫ (ambientFormsAt X O 5).inv) hD

/-- The actual two-term filtered complex associated to the local
Hodge ideal conditions. -/
def PointIdealPoleTerms.complex : CochainComplex.Plus (Sh X) :=
  twoTerm ((sheafify X).map K.d) 5

variable [ChartedSpace Model ((Opens.toTopCat X).obj O)]
  [IsManifold 𝓘(ℂ, Model) ∞ ((Opens.toTopCat X).obj O)]

/-- The chosen ordinary holomorphic comparison, including the actual
degreewise comparison from intersections with the complement. -/
structure PointIdealOrdinaryComparison where
  ordinary : OrdinaryComparison X O Model
  directImage : ambientForms X O ≅
    ((J X O).mapHomologicalComplex (.up ℤ)).obj (openHolomorphicDeRham X O Model).obj
  degreeSix : IsZero ((ambientForms X O).X 6)

/-- The filtered de Rham term is realized by the usual sheafification
of the two actual presheafs and its map to ordinary cohomology. -/
def PointIdealPoleTerms.filteredPresentation (B : PointIdealOrdinaryComparison (X := X) (O := O)) :
    FilteredPresentation X O Model where
  comparison := B.ordinary
  term := K.complex
  inclusion := (CochainComplex.Plus.fullyFaithfulι (Sh X)).preimage
    (toCochainComplex ((sheafify X).map K.d) 5 (ambientForms X O)
      (leftTerm K) (rightTerm K) (term_differential K) (B.degreeSix.eq_zero_of_tgt _) ≫ B.directImage.hom)

/-- The last-degree edge induces the sheaf map of the actual highest
pole term into holomorphic forms on the complement. -/
theorem PointIdealPoleTerms.lastTermInclusion_filteredPresentation_f
    (B : PointIdealOrdinaryComparison (X := X) (O := O)) :
    ((lastTermInclusion ((sheafify X).map K.d) 5).hom ≫ (K.filteredPresentation B).inclusion.hom).f 5 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 5 ((sheafify X).obj K.five)).hom ≫
        (sheafify X).map K.inclFive ≫ (ambientFormsAt X O 5).inv ≫ B.directImage.hom.f 5 := by
  let d := (sheafify X).map K.d
  let g := toCochainComplex d 5 (ambientForms X O) (leftTerm K) (rightTerm K)
    (term_differential K) (B.degreeSix.eq_zero_of_tgt _)
  change ((lastTermInclusion d 5).hom ≫ g ≫ B.directImage.hom).f 5 = _
  rw [← Category.assoc,HomologicalComplex.comp_f,lastTermInclusion_toCochainComplex_f]
  simp only [rightTerm,Category.assoc]

/-- The algebraic regular locus away from the marked points. -/
structure SmoothAwayFromMarks (P : AlgebraicPair X (O : Set X)) (S : Set X) where
  regular : Over (Spec (.of ℂ))
  inclusion : regular ⟶ P.support
  openImmersion : IsOpenImmersion inclusion.left
  smooth : Smooth regular.hom
  image : P.coordinates ⁻¹' Set.range (schemeComplexPoints.map (inclusion ≫ P.inclusion)) =
    (O : Set X)ᶜ \ S

/-- At each marked point a chosen local affine equation has the two
specified Hodge ideals. Reindexing by an invertible complex linear
coordinate and multiplying the equation by a nonzero constant leave
the local ideals unchanged up to the analytic identification. -/
def PointHodgeIdealPattern (I : LocalHodgeIdealReadout)
    (A : DivisorAtlas X O) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ (a : A.Index) (z : Model) (L : Model ≃L[ℂ] Model) (c : ℂ)
    (g : OriginGerm 5), A.chart a z = x ∧ c ≠ 0 ∧
      g.val = ((fun t : Model => c * A.equation a (z + L t)) : Filter.Germ (𝓝 (0 : Model)) ℂ) ∧
      I g 0 = ⊤ ∧ I g 1 = originIdeal 5

#print axioms PointIdealPoleTerms.filteredPresentation

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
