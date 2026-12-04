import MumfordUpstream.CubicAmbientPoleInclusion
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafComplex
import OAI.Algebra.Homology.MapExtend

/-! # Direct image of the holomorphic complex of the actual open complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev U := ambientComplement
private abbrev preimageComplement (W : Opens CompactAmbient) : Opens U := (Opens.map U.inclusion').obj W

/-- The top open on the ambient space intersected with the complement is
the same complex manifold as the complement. -/
def toWholeComplement (x : ↥U) : ↥((⊤ : Opens CompactAmbient) ⊓ U) := ⟨x.val, trivial, x.property⟩

theorem toWholeComplement_holomorphic : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ toWholeComplement := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

private def intersectionToPreimage (W : Opens CompactAmbient) : ↥(W ⊓ U) → preimageComplement W :=
  fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩

private def preimageToIntersection (W : Opens CompactAmbient) : preimageComplement W → ↥(W ⊓ U) :=
  fun x => ⟨x.val.val, x.property, x.val.property⟩

private theorem intersectionToPreimage_holomorphic (W : Opens CompactAmbient) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (intersectionToPreimage W) := by
  rw [← ContMDiff.subtypeVal_comp_iff, ← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

private theorem preimageToIntersection_holomorphic (W : Opens CompactAmbient) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (preimageToIntersection W) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  change ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
    ((Subtype.val : U → CompactAmbient) ∘ (Subtype.val : preimageComplement W → U))
  exact (contMDiff_subtype_val (U := U)).comp (contMDiff_subtype_val (U := preimageComplement W))

private theorem pullbackComplex_congr {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace AmbientModel M] [ChartedSpace AmbientModel N]
    [IsManifold 𝓘(ℂ, AmbientModel) ∞ M] [IsManifold 𝓘(ℂ, AmbientModel) ∞ N]
    (f g : M → N) (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
    (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : f = g) :
    Holomorphic.HolomorphicPullback.pullbackCochainMap f hf =
      Holomorphic.HolomorphicPullback.pullbackCochainMap g hg := by
  subst g
  rfl

private def intersectionComplexIso (W : Opens CompactAmbient) :
    Holomorphic.DeRhamComplex.complex AmbientModel (↥(W ⊓ U)) ≅
      Holomorphic.DeRhamComplex.complex AmbientModel (preimageComplement W) where
  hom := Holomorphic.HolomorphicPullback.pullbackCochainMap (preimageToIntersection W)
    (preimageToIntersection_holomorphic W)
  inv := Holomorphic.HolomorphicPullback.pullbackCochainMap (intersectionToPreimage W)
    (intersectionToPreimage_holomorphic W)
  hom_inv_id := by
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact (pullbackComplex_congr _ id _ contMDiff_id (by funext x; rfl)).trans
      Holomorphic.HolomorphicPullback.pullbackCochainMap_id
  inv_hom_id := by
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact (pullbackComplex_congr _ id _ contMDiff_id (by funext x; rfl)).trans
      Holomorphic.HolomorphicPullback.pullbackCochainMap_id

private def complementPresheafOfComplexesIso :
    (intersectWithAmbientComplement.op ⋙ Holomorphic.Presheaf.presheafOfComplexes AmbientModel CompactAmbient) ≅
      ((Opens.map U.inclusion').op ⋙ Holomorphic.Presheaf.presheafOfComplexes AmbientModel U) :=
  NatIso.ofComponents (fun W => intersectionComplexIso W.unop) (by
    intro V W f
    change Holomorphic.Presheaf.restrict AmbientModel CompactAmbient (inf_le_inf_right U (leOfHom f.unop)) ≫
      (intersectionComplexIso W.unop).hom =
        (intersectionComplexIso V.unop).hom ≫ Holomorphic.Presheaf.restrict AmbientModel U
          (leOfHom ((Opens.map U.inclusion').map f.unop))
    unfold Holomorphic.Presheaf.restrict intersectionComplexIso
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp,
      ← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    exact pullbackComplex_congr _ _ _ _ (by funext x; rfl))

private abbrev topComplex := Holomorphic.SheafComplex.sheafComplex AmbientModel U

abbrev complementPushforwardSheaf := TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) U.inclusion'

local instance : complementPushforwardSheaf.Additive where
  map_add := by intros; rfl

private def complementHolomorphicPresheafDirectImageIso :
    ambientComplementPresheafDeRham ≅
      ((sheafToPresheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).mapHomologicalComplex
        (.up ℕ)).obj ((complementPushforwardSheaf.mapHomologicalComplex (.up ℕ)).obj topComplex) := by
  let η := complementPresheafOfComplexesIso
  let J := Opens.grothendieckTopology U
  let P := Holomorphic.Presheaf.presheafComplex AmbientModel U
  let B := (Opens.map U.inclusion').op
  let F := intersectWithAmbientComplement.op ⋙ Holomorphic.Presheaf.presheafOfComplexes AmbientModel CompactAmbient
  let A := (sheafificationAdjunction J (ModuleCat.{0} ℂ)).unit
  let e (n : ℕ) : P.X n ≅ (topComplex.X n).obj := by
    haveI := isIso_toSheafify J (Holomorphic.LocalDescent.holomorphicPresheaf_isSheaf AmbientModel U n)
    exact asIso (toSheafify J (P.X n))
  let term (n : ℕ) : ambientComplementPresheafDeRham.X n ≅
      ((complementPushforwardSheaf.obj (topComplex.X n))).obj := by
    refine NatIso.ofComponents (fun W => (HomologicalComplex.eval _ _ n).mapIso (η.app W) ≪≫
      (e n).app (op (preimageComplement W.unop))) ?_
    intro V W f
    change (F.map f).f n ≫ ((η.app W).hom.f n ≫ (e n).hom.app (B.obj W)) =
      ((η.app V).hom.f n ≫ (e n).hom.app (B.obj V)) ≫ (topComplex.X n).obj.map (B.map f)
    rw [Category.assoc, ← (e n).hom.naturality (B.map f), ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => t ≫ (e n).hom.app (B.obj W))
      (congrArg (fun g => g.f n) (η.hom.naturality f))
  refine HomologicalComplex.Hom.isoOfComponents term ?_
  · intro i j hij
    apply NatTrans.ext
    funext W
    change ((η.app W).hom.f i ≫ (e i).hom.app (B.obj W)) ≫ (topComplex.d i j).hom.app (B.obj W) =
      (F.obj W).d i j ≫ ((η.app W).hom.f j ≫ (e j).hom.app (B.obj W))
    have h := congrArg (fun g => g.app (B.obj W)) (A.naturality (P.d i j))
    change (P.d i j).app (B.obj W) ≫ (e j).hom.app (B.obj W) =
      (e i).hom.app (B.obj W) ≫ (topComplex.d i j).hom.app (B.obj W) at h
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => t ≫ (e j).hom.app (B.obj W)) ((η.hom.app W).comm i j)

private def ambientComplementDirectImageNatIso : ambientComplementDeRhamOnAmbientNat ≅
    (complementPushforwardSheaf.mapHomologicalComplex (.up ℕ)).obj topComplex := by
  let P := (complementPushforwardSheaf.mapHomologicalComplex (.up ℕ)).obj topComplex
  let G := ambientSheafify.mapHomologicalComplex (.up ℕ)
  let c := (Holomorphic.SheafComplex.complexSheafificationAdjunction CompactAmbient).counit
  exact G.mapIso complementHolomorphicPresheafDirectImageIso ≪≫ asIso (c.app P)

private theorem ambientComplementDirectImageNatIso_unit_comp :
    (Holomorphic.SheafComplex.complexSheafificationAdjunction CompactAmbient).unit.app ambientComplementPresheafDeRham ≫
      ((sheafToPresheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).mapHomologicalComplex
        (.up ℕ)).map ambientComplementDirectImageNatIso.hom = complementHolomorphicPresheafDirectImageIso.hom := by
  let J := Opens.grothendieckTopology CompactAmbient
  let adj := Holomorphic.SheafComplex.complexSheafificationAdjunction CompactAmbient
  let G := ambientSheafify.mapHomologicalComplex (.up ℕ)
  let H := (sheafToPresheaf J (ModuleCat.{0} ℂ)).mapHomologicalComplex (.up ℕ)
  let P := (complementPushforwardSheaf.mapHomologicalComplex (.up ℕ)).obj topComplex
  let e := complementHolomorphicPresheafDirectImageIso.hom
  change adj.unit.app ambientComplementPresheafDeRham ≫ H.map (G.map e ≫ adj.counit.app P) = e
  have h : e ≫ adj.unit.app (H.obj P) = adj.unit.app ambientComplementPresheafDeRham ≫ H.map (G.map e) :=
    adj.unit.naturality e
  rw [H.map_comp, ← Category.assoc, ← h, Category.assoc]
  exact (congrArg (e ≫ ·) (adj.right_triangle_components P)).trans (Category.comp_id _)

/-- At an actual open the presheaf representative is pulled back by
the chart identification before taking its germ in the complement sheaf. -/
theorem ambientComplementDirectImageUnitApp (n : ℕ) (W : Opens CompactAmbient) :
    (toSheafify (Opens.grothendieckTopology CompactAmbient) (ambientComplementPresheafDeRham.X n)).app (op W) ≫
      (ambientComplementDirectImageNatIso.hom.f n).hom.app (op W) =
    (intersectionComplexIso W).hom.f n ≫
      (toSheafify (Opens.grothendieckTopology U) ((Holomorphic.Presheaf.presheafComplex AmbientModel U).X n)).app
        (op (preimageComplement W)) := by
  exact congrArg (fun f => (f.f n).app (op W)) ambientComplementDirectImageNatIso_unit_comp

/-- The actual holomorphic de Rham complex on the open complement. -/
def complementHolomorphicComplex : CochainComplex (Holomorphic.SheafComplex.sheafCategory U) ℤ :=
  topComplex.extend (ComplexShape.embeddingUpIntGE 0)

/-- The complex formed from intersections in the ambient space is canonically
the degreewise direct image of the holomorphic complex on the complement. -/
def ambientComplementDirectImageIso : ambientComplementDeRhamOnAmbient ≅
    (complementPushforwardSheaf.mapHomologicalComplex (.up ℤ)).obj complementHolomorphicComplex := by
  let E := ComplexShape.embeddingUpIntGE 0
  exact (E.extendFunctor AmbientComplexSheaves).mapIso ambientComplementDirectImageNatIso ≪≫
    (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso complementPushforwardSheaf topComplex E).symm

abbrev complementExtendXAt (n : ℕ) : complementHolomorphicComplex.X (n : ℤ) ≅ topComplex.X n :=
  topComplex.extendXIso (ComplexShape.embeddingUpIntGE 0) (by simp : (ComplexShape.embeddingUpIntGE 0).f n = (n : ℤ))

theorem ambientComplementDirectImageIso_hom_f (n : ℕ) :
    (extendXAt n).inv ≫ ambientComplementDirectImageIso.hom.f (n : ℤ) ≫
      complementPushforwardSheaf.map (complementExtendXAt n).hom = ambientComplementDirectImageNatIso.hom.f n := by
  let E := ComplexShape.embeddingUpIntGE 0
  let P := (complementPushforwardSheaf.mapHomologicalComplex (.up ℕ)).obj topComplex
  let J := complementPushforwardSheaf
  let c := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso J topComplex E
  let t := P.extendXIso E (by simp [E] : E.f n = (n : ℤ))
  let w := complementExtendXAt n
  have h : c.hom.f (n : ℤ) = J.map w.hom ≫ t.inv :=
    OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_hom_f J topComplex E
      (by simp [E] : E.f n = (n : ℤ))
  have h' : c.inv.f (n : ℤ) ≫ J.map w.hom = t.hom := by
    have he := congrArg (fun m => m.f (n : ℤ)) c.inv_hom_id
    change c.inv.f (n : ℤ) ≫ c.hom.f (n : ℤ) = 𝟙 _ at he
    rw [h, ← Category.assoc] at he
    apply (cancel_mono t.inv).mp
    exact he.trans (t.hom_inv_id.symm)
  change (extendXAt n).inv ≫ (HomologicalComplex.extendMap ambientComplementDirectImageNatIso.hom E ≫ c.inv).f
    (n : ℤ) ≫ J.map w.hom = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ (by simp [E] : E.f n = (n : ℤ))]
  change (extendXAt n).inv ≫ ((extendXAt n).hom ≫ ambientComplementDirectImageNatIso.hom.f n ≫ t.inv) ≫
     c.inv.f (n : ℤ) ≫ J.map w.hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h', Iso.inv_hom_id, Category.comp_id]

/-- On the top open, the derived-complex inclusion uses the usual
restriction of the representative differential form to the complement. -/
theorem ambientComplementDirectImage_top_apply (n : ℕ)
    (a : (Holomorphic.DeRhamComplex.complex AmbientModel (↥((⊤ : Opens CompactAmbient) ⊓ U))).X n) :
    ((extendXAt n).inv ≫ ambientComplementDirectImageIso.hom.f (n : ℤ) ≫
        complementPushforwardSheaf.map (complementExtendXAt n).hom).hom.app (op (⊤ : Opens CompactAmbient))
        (((toSheafify (Opens.grothendieckTopology CompactAmbient) (ambientComplementPresheafDeRham.X n)).app
          (op (⊤ : Opens CompactAmbient))) a) =
      ((toSheafify (Opens.grothendieckTopology U) ((Holomorphic.Presheaf.presheafComplex AmbientModel U).X n)).app
          (op (⊤ : Opens U)))
        ((Holomorphic.HolomorphicPullback.pullback
            (Subtype.val : (⊤ : Opens U) → U) contMDiff_subtype_val n)
           (Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic n a)) := by
  rw [ambientComplementDirectImageIso_hom_f]
  let A := (⊤ : Opens CompactAmbient)
  let B := (⊤ : Opens U)
  have h := ConcreteCategory.congr_hom (ambientComplementDirectImageUnitApp n A) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  refine h.trans ?_
  let g : ↥B → U := Subtype.val
  let hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g := contMDiff_subtype_val
  let u := (toSheafify (Opens.grothendieckTopology U)
    ((Holomorphic.Presheaf.presheafComplex AmbientModel U).X n)).app (op B)
  change u
      (Holomorphic.HolomorphicPullback.pullback (preimageToIntersection A) (preimageToIntersection_holomorphic A) n a) =
    u
      (Holomorphic.HolomorphicPullback.pullback g hg n
        (Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic n a))
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

#print axioms ambientComplementDirectImageIso
#print axioms ambientComplementDirectImageUnitApp
#print axioms ambientComplementDirectImageIso_hom_f
#print axioms ambientComplementDirectImage_top_apply

end

end MumfordUpstream.CubicAmbientTopology
