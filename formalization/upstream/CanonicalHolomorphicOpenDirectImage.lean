import MumfordUpstream.ProjectivePointIdealDeRham
import MumfordUpstream.CanonicalHolomorphicBettiRealization
import Mumford.DerivedOpenSupport

/-! The holomorphic complex formed on intersections with the open
complement is canonically its ordinary sheaf direct image. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Functor
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.FilteredHolomorphicBettiRealization
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable (X : TopCat.{0}) (O : Opens X)
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

private abbrev M := ModuleCat.{0} ℂ
private abbrev T := (Opens.toTopCat X).obj O
private abbrev Sh (Y : TopCat.{0}) := TopCat.Sheaf M Y
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev J := TopCat.Sheaf.pushforward M O.inclusion'
private abbrev Γ (Y : TopCat.{0}) : Sh Y ⥤ M := Sheaf.Γ (Opens.grothendieckTopology Y) M
private abbrev pre (W : Opens X) : Opens O := (Opens.map O.inclusion').obj W
local instance canonicalImageDerived (Y : TopCat.{0}) :
    HasDerivedCategory.{1} (Sh Y) := HasDerivedCategory.standard _
local instance canonicalImageModule : HasDerivedCategory.{1} M := HasDerivedCategory.standard _
local instance canonicalImageAdditive : (J X O).Additive where map_add := by intros; rfl
local instance canonicalImageΓAdjoint (Y : TopCat.{0}) : (Γ Y).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology Y) M).isRightAdjoint
local instance canonicalImageΓAdditive (Y : TopCat.{0}) : (Γ Y).Additive :=
  Functor.additive_of_preserves_binary_products _

private def intersectionToPreimage (W : Opens X) : ↥(W ⊓ O) → pre X O W :=
  fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩

private def preimageToIntersection (W : Opens X) : pre X O W → ↥(W ⊓ O) :=
  fun x => ⟨x.val.val, x.property, x.val.property⟩

private theorem forward_holomorphic (W : Opens X) :
    ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (intersectionToPreimage X O W) := by
  rw [← ContMDiff.subtypeVal_comp_iff, ← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

private theorem inverse_holomorphic (W : Opens X) :
    ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (preimageToIntersection X O W) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  change ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ ((Subtype.val : O → X) ∘
    (Subtype.val : pre X O W → O))
  exact (contMDiff_subtype_val (U := O)).comp (contMDiff_subtype_val (U := pre X O W))

private theorem complexMap_congr {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace Model U] [ChartedSpace Model V]
    [IsManifold 𝓘(ℂ, Model) ∞ U] [IsManifold 𝓘(ℂ, Model) ∞ V]
    (f g : U → V) (hf : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ f)
    (hg : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ g) (h : f = g) :
    Holomorphic.HolomorphicPullback.pullbackCochainMap f hf =
      Holomorphic.HolomorphicPullback.pullbackCochainMap g hg := by
  subst g
  rfl

private def intersectionComplexIso (W : Opens X) :
    Holomorphic.DeRhamComplex.complex Model (↥(W ⊓ O)) ≅
      Holomorphic.DeRhamComplex.complex Model (pre X O W) where
  hom := Holomorphic.HolomorphicPullback.pullbackCochainMap (preimageToIntersection X O W)
    (inverse_holomorphic X O W)
  inv := Holomorphic.HolomorphicPullback.pullbackCochainMap (intersectionToPreimage X O W)
    (forward_holomorphic X O W)
  hom_inv_id := by
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact (complexMap_congr _ id _ contMDiff_id (by funext x; rfl)).trans
      Holomorphic.HolomorphicPullback.pullbackCochainMap_id
  inv_hom_id := by
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact (complexMap_congr _ id _ contMDiff_id (by funext x; rfl)).trans
      Holomorphic.HolomorphicPullback.pullbackCochainMap_id

private def intersectionsPresheafIso :
    ((meetWithComplement X O).op ⋙ Holomorphic.Presheaf.presheafOfComplexes Model X) ≅
      ((Opens.map O.inclusion').op ⋙ Holomorphic.Presheaf.presheafOfComplexes Model O) :=
  NatIso.ofComponents (fun W => intersectionComplexIso X O W.unop) (by
    intro V W f
    change Holomorphic.Presheaf.restrict Model X (inf_le_inf_right O (leOfHom f.unop)) ≫
      (intersectionComplexIso X O W.unop).hom = (intersectionComplexIso X O V.unop).hom ≫
        Holomorphic.Presheaf.restrict Model O (leOfHom ((Opens.map O.inclusion').map f.unop))
    unfold Holomorphic.Presheaf.restrict intersectionComplexIso
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp,
      ← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact complexMap_congr _ _ _ _ (by funext x; rfl))

private abbrev K := Holomorphic.SheafComplex.sheafComplex Model O

private def presheafDirectImageIso :
    complementPresheafComplex X O ≅
      ((sheafToPresheaf (Opens.grothendieckTopology X) M).mapHomologicalComplex
        (.up ℕ)).obj (((J X O).mapHomologicalComplex (.up ℕ)).obj (K X O)) := by
  let η := intersectionsPresheafIso X O
  let G := Opens.grothendieckTopology O
  let P := Holomorphic.Presheaf.presheafComplex Model O
  let B := (Opens.map O.inclusion').op
  let F := (meetWithComplement X O).op ⋙ Holomorphic.Presheaf.presheafOfComplexes Model X
  let A := (sheafificationAdjunction G M).unit
  let e (n : ℕ) : P.X n ≅ ((K X O).X n).obj := by
    haveI := isIso_toSheafify G (Holomorphic.LocalDescent.holomorphicPresheaf_isSheaf Model O n)
    exact asIso (toSheafify G (P.X n))
  let term (n : ℕ) : (complementPresheafComplex X O).X n ≅ ((J X O).obj ((K X O).X n)).obj := by
    refine NatIso.ofComponents (fun W => (HomologicalComplex.eval _ _ n).mapIso (η.app W) ≪≫
      (e n).app (op (pre X O W.unop))) ?_
    intro V W f
    change (F.map f).f n ≫ ((η.app W).hom.f n ≫ (e n).hom.app (B.obj W)) =
      ((η.app V).hom.f n ≫ (e n).hom.app (B.obj V)) ≫ ((K X O).X n).obj.map (B.map f)
    rw [Category.assoc, ← (e n).hom.naturality (B.map f), ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => t ≫ (e n).hom.app (B.obj W))
      (congrArg (fun g => g.f n) (η.hom.naturality f))
  refine HomologicalComplex.Hom.isoOfComponents term ?_
  intro i j hij
  apply NatTrans.ext
  funext W
  change ((η.app W).hom.f i ≫ (e i).hom.app (B.obj W)) ≫ ((K X O).d i j).hom.app (B.obj W) =
    (F.obj W).d i j ≫ ((η.app W).hom.f j ≫ (e j).hom.app (B.obj W))
  have h := congrArg (fun g => g.app (B.obj W)) (A.naturality (P.d i j))
  change (P.d i j).app (B.obj W) ≫ (e j).hom.app (B.obj W) =
    (e i).hom.app (B.obj W) ≫ ((K X O).d i j).hom.app (B.obj W) at h
  rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ (e j).hom.app (B.obj W)) ((η.hom.app W).comm i j)

private def directImageNatIso : ambientFormsNat X O ≅ ((J X O).mapHomologicalComplex (.up ℕ)).obj (K X O) := by
  let P := ((J X O).mapHomologicalComplex (.up ℕ)).obj (K X O)
  let G := (presheafToSheaf (Opens.grothendieckTopology X) M).mapHomologicalComplex (.up ℕ)
  let c := (Holomorphic.SheafComplex.complexSheafificationAdjunction X).counit
  exact G.mapIso (presheafDirectImageIso X O) ≪≫ asIso (c.app P)

private theorem directImageNatIso_unit_comp :
    (Holomorphic.SheafComplex.complexSheafificationAdjunction X).unit.app (complementPresheafComplex X O) ≫
      ((sheafToPresheaf (Opens.grothendieckTopology X) M).mapHomologicalComplex
        (.up ℕ)).map (directImageNatIso X O).hom = (presheafDirectImageIso X O).hom := by
  let adj := Holomorphic.SheafComplex.complexSheafificationAdjunction X
  let G := (presheafToSheaf (Opens.grothendieckTopology X) M).mapHomologicalComplex (.up ℕ)
  let H := (sheafToPresheaf (Opens.grothendieckTopology X) M).mapHomologicalComplex (.up ℕ)
  let P := ((J X O).mapHomologicalComplex (.up ℕ)).obj (K X O)
  let e := (presheafDirectImageIso X O).hom
  change adj.unit.app (complementPresheafComplex X O) ≫ H.map (G.map e ≫ adj.counit.app P) = e
  have h : e ≫ adj.unit.app (H.obj P) = adj.unit.app (complementPresheafComplex X O) ≫ H.map (G.map e) :=
    adj.unit.naturality e
  rw [H.map_comp,← Category.assoc,← h,Category.assoc]
  exact (congrArg (e ≫ ·) (adj.right_triangle_components P)).trans (Category.comp_id _)

private theorem directImageUnitApp (n : ℕ) (W : Opens X) :
    (toSheafify (Opens.grothendieckTopology X) ((complementPresheafComplex X O).X n)).app (op W) ≫
      ((directImageNatIso X O).hom.f n).hom.app (op W) =
    (intersectionComplexIso X O W).hom.f n ≫
      (toSheafify (Opens.grothendieckTopology O) ((Holomorphic.Presheaf.presheafComplex Model O).X n)).app
        (op (pre X O W)) :=
  congrArg (fun f => (f.f n).app (op W)) (directImageNatIso_unit_comp X O)

/-- The ordinary sheaf direct image with its canonical identification
on the intersections of opens. -/
def canonicalAmbientDirectImage :
    ambientForms X O ≅ ((J X O).mapHomologicalComplex (.up ℤ)).obj (K X O |>.extend E) :=
  (E.extendFunctor (Sh X)).mapIso (directImageNatIso X O) ≪≫
    (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (J X O) (K X O) E).symm

abbrev ambientExtendXAt (n : ℕ) : (ambientForms X O).X (n : ℤ) ≅ (ambientFormsNat X O).X n :=
  (ambientFormsNat X O).extendXIso E (by simp : E.f n = (n : ℤ))

abbrev complementExtendXAt (n : ℕ) : ((K X O).extend E).X (n : ℤ) ≅ (K X O).X n :=
  (K X O).extendXIso E (by simp : E.f n = (n : ℤ))

private theorem canonicalAmbientDirectImage_hom_f (n : ℕ) :
    (ambientExtendXAt X O n).inv ≫ (canonicalAmbientDirectImage X O).hom.f (n : ℤ) ≫
      (J X O).map (complementExtendXAt X O n).hom = (directImageNatIso X O).hom.f n := by
  let P := ((J X O).mapHomologicalComplex (.up ℕ)).obj (K X O)
  let c := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (J X O) (K X O) E
  let t := P.extendXIso E (by simp [E] : E.f n = (n : ℤ))
  let w := complementExtendXAt X O n
  have h : c.hom.f (n : ℤ) = (J X O).map w.hom ≫ t.inv :=
    OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_hom_f (J X O) (K X O) E
      (by simp [E] : E.f n = (n : ℤ))
  have h' : c.inv.f (n : ℤ) ≫ (J X O).map w.hom = t.hom := by
    have he := congrArg (fun m => m.f (n : ℤ)) c.inv_hom_id
    change c.inv.f (n : ℤ) ≫ c.hom.f (n : ℤ) = 𝟙 _ at he
    rw [h,← Category.assoc] at he
    apply (cancel_mono t.inv).mp
    exact he.trans (t.hom_inv_id.symm)
  change (ambientExtendXAt X O n).inv ≫ (HomologicalComplex.extendMap (directImageNatIso X O).hom E ≫ c.inv).f
    (n : ℤ) ≫ (J X O).map w.hom = _
  rw [HomologicalComplex.comp_f,HomologicalComplex.extendMap_f _ _ (by simp [E] : E.f n = (n : ℤ))]
  change (ambientExtendXAt X O n).inv ≫ ((ambientExtendXAt X O n).hom ≫ (directImageNatIso X O).hom.f n ≫ t.inv) ≫
    c.inv.f (n : ℤ) ≫ (J X O).map w.hom = _
  simp only [Category.assoc,Iso.inv_hom_id_assoc,h',Iso.inv_hom_id,Category.comp_id]

/-- The degreewise comparison applies the literal coordinate
identification between an intersection and the open preimage. -/
theorem canonicalAmbientDirectImage_apply (n : ℕ) (W : Opens X)
    (a : (Holomorphic.DeRhamComplex.complex Model (↥(W ⊓ O))).X n) :
    ((ambientExtendXAt X O n).inv ≫ (canonicalAmbientDirectImage X O).hom.f (n : ℤ) ≫
        (J X O).map (complementExtendXAt X O n).hom).hom.app (op W)
      (((toSheafify (Opens.grothendieckTopology X) ((complementPresheafComplex X O).X n)).app (op W)) a) =
    ((toSheafify (Opens.grothendieckTopology O) ((Holomorphic.Presheaf.presheafComplex Model O).X n)).app (op (pre X O W)))
      (Holomorphic.HolomorphicPullback.pullback (preimageToIntersection X O W) (inverse_holomorphic X O W) n a) := by
  rw [canonicalAmbientDirectImage_hom_f]
  have h := ConcreteCategory.congr_hom (directImageUnitApp X O n W) a
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  exact h

private theorem directImage_preservesInjectives : (J X O).PreservesInjectiveObjects := by
  let j : T X O ⟶ X := O.inclusion'
  let h : Topology.IsOpenEmbedding j := O.isOpenEmbedding
  let : h.functor.IsContinuous (Opens.grothendieckTopology (T X O)) (Opens.grothendieckTopology X) :=
    Topology.IsOpenEmbedding.functor_isContinuous h
  let : (Opens.map j).IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology (T X O)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map j
    · exact coverPreserving_opens_map j
  let R := h.sheafPullback M
  let adj : R ⊣ J X O := h.isOpenMap.adjunction.sheafPushforwardContinuous
    (Opens.grothendieckTopology (T X O)) (Opens.grothendieckTopology X)
  let : R.PreservesMonomorphisms := by
    constructor
    intro A B f hf
    let F := sheafToPresheaf (Opens.grothendieckTopology (T X O)) M
    apply F.mono_of_mono_map
    apply (NatTrans.mono_iff_mono_app _).2
    intro W
    change Mono (((sheafToPresheaf (Opens.grothendieckTopology X) M).map f).app (h.functor.op.obj W))
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

private def globalTopIso (Y : TopCat.{0}) : Γ Y ≅ (sheafSections (Opens.grothendieckTopology Y) M).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens Y))

def complementSectionsIso : J X O ⋙ Γ X ≅ Γ (T X O) :=
  isoWhiskerLeft (J X O) (globalTopIso X) ≪≫ Iso.refl _ ≪≫ (globalTopIso (T X O)).symm

/-- Equality of termwise global cochains for an open direct image. -/
def canonicalComplementCochainSections (L : CochainComplex.Plus (Sh (T X O))) :
    (Γ X).mapCochainComplexPlus.obj ((J X O).mapCochainComplexPlus.obj L) ⟶
      (Γ (T X O)).mapCochainComplexPlus.obj L :=
  (mapCochainComplexPlusCompNatIso (J X O) (Γ X) (complementSectionsIso X O)).hom.app L

theorem canonicalComplementCochainSections_f (L : CochainComplex.Plus (Sh (T X O))) (i : ℤ) :
    (canonicalComplementCochainSections X O L).hom.f i = (complementSectionsIso X O).hom.app (L.obj.X i) :=
  mapCochainComplexPlusCompNatIso_hom_f ..

/-- The standard derived restriction-of-global-sections comparison
along an open immersion. -/
def canonicalComplementDerivedSections :
    (J X O).rightDerivedFunctorPlus ⋙ (Γ X).rightDerivedFunctorPlus ≅ (Γ (T X O)).rightDerivedFunctorPlus := by
  letI := directImage_preservesInjectives X O
  exact (rightDerivedCompositionIsoOfPreservesInjectives (J X O) (Γ X)).symm ≪≫
    rightDerivedNatIso (complementSectionsIso X O)

/-- Derived comparison commutes with the underived edge and the
ordinary equality of global sections. -/
theorem canonicalComplementDerivedSections_unit (L : CochainComplex.Plus (Sh (T X O))) :
    (Γ X).rightDerivedFunctorPlusUnit.app ((J X O).mapCochainComplexPlus.obj L) ≫
      (Γ X).rightDerivedFunctorPlus.map ((J X O).rightDerivedFunctorPlusUnit.app L) ≫
      ((canonicalComplementDerivedSections X O).app (DerivedCategory.Plus.Q.obj L)).hom =
    (DerivedCategory.Plus.Q (C := M)).map (canonicalComplementCochainSections X O L) ≫
      (Γ (T X O)).rightDerivedFunctorPlusUnit.app L := by
  let : (J X O).PreservesInjectiveObjects := directImage_preservesInjectives X O
  exact rightDerivedCompNatIso_normalized (J X O) (Γ X) (complementSectionsIso X O) (fun K => by
    have (i : ℤ) : Injective (((J X O).mapCochainComplexPlus.obj
        ((InjectiveObject.ι (Sh (T X O))).mapCochainComplexPlus.obj K)).obj.X i) := by
      change Injective ((J X O).obj (K.obj.X i).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective (Γ X) _) L

variable [MetrizableSpace (T X O)]

local instance canonicalOpenCharts : ChartedSpace Model (T X O) :=
  inferInstanceAs (ChartedSpace Model (↥O))
local instance canonicalOpenManifold : IsManifold 𝓘(ℂ, Model) ∞ (T X O) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, Model) ∞ (↥O))

local instance canonicalOpenContractible : StronglyLocallyContractibleSpace (T X O) :=
  stronglyLocallyContractibleSpace_opens_of_chartedSpace Model X O

/-- The ordinary comparison for the point-ideal pole calculation is
fixed by holomorphic restriction and the singular augmentation. -/
def canonicalPointIdealOrdinaryComparison
    (hSix : IsZero ((ambientForms X O).X 6)) :
    PointIdealOrdinaryComparison (X := X) (O := O) where
  ordinary := ⟨canonicalComplementDerivedSections X O, holomorphicBettiIso (T X O) Model⟩
  directImage := canonicalAmbientDirectImage X O
  degreeSix := hSix

/-- The analytic charts and their reduced divisor equations are
the analytifications of polynomial affine charts of the same pair.
This retains the scheme-theoretic principal ideal of the divisor. -/
def AlgebraicDivisorChartEquations (P : AlgebraicPair X (O : Set X))
    (A : DivisorAtlas X O) : Prop :=
  ∀ a : A.Index, ∃ (ι : Type) (_ : Fintype ι) (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (L : Model ≃L[ℂ] (ι → ℂ)) (e : MvPolynomial ι ℂ ≃ₐ[ℂ] R) (f : R) (u : ℂ)
      (j : affineSchemeOver ℂ R ⟶ P.ambient)
      (s : Spec (.of (R ⧸ Ideal.span ({f} : Set R))) ⟶ P.support.left),
    u ≠ 0 ∧ IsOpenImmersion j.left ∧
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({f} : Set R)))))
      s j.left P.inclusion.left ∧
    ∀ x, let evalAt := (MvPolynomial.aeval (L x)).comp e.symm.toAlgHom
      P.coordinates (A.chart a x) =
        schemeComplexPoints.map j (affineSchemePointHomeomorph R evalAt) ∧
      A.equation a x = u * evalAt f

/-- Saito's filtered comparison in the specialization of Mustaţă–Popa,
*Hodge ideals*, Lemma 7.1 and Proposition 8.2. In dimension five,
`F⁴ DR(𝒪(*D))` has the degree-four term `Ω⁴(D)` when `I₀(D) = 𝒪`
and the degree-five term `Ω⁵(2D) ⊗ I₁(D)`. Here `I₁(D)` is the
reduced ideal of the finite marked set. The ordinary comparison
uses holomorphic restriction and the singular augmentation. -/
def SaitoPointIdealFilteredDeRham (I : LocalHodgeIdealReadout)
    (L : HodgeFiltrationReadout) : Prop :=
  ∀ {X : TopCat.{0}} {O : Opens X} [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]
    [MetrizableSpace ((Opens.toTopCat X).obj O)]
    (P : AlgebraicPair X (O : Set X)), SmoothProjectiveHypersurface P →
    ∀ (A : DivisorAtlas X O) (S : Set X), S.Finite → S ⊆ (O : Set X)ᶜ →
    AlgebraicDivisorChartEquations X O P A → SmoothAwayFromMarks P S →
    PointHodgeIdealPattern I A S →
    ∀ (K : PointIdealPoleTerms X O A S) (hSix : IsZero ((ambientForms X O).X 6)),
      L.onComplement P 5 4 =
        ((K.filteredPresentation (canonicalPointIdealOrdinaryComparison X O hSix)).bettiMap X O 5).hom.range

#print axioms canonicalPointIdealOrdinaryComparison
#print axioms canonicalAmbientDirectImage_apply
#print axioms canonicalComplementDerivedSections_unit

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
