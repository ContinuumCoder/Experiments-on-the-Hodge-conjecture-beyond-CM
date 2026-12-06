import MumfordUpstream.SmoothCurveFlatFibreClass
import MumfordUpstream.CurveHilbertFibreClass
import MumfordUpstream.CurveHilbertDimensionBounds

/-! A single ordinary Betti class on the total space over a smooth
curve restricts to the actual Hilbert cycle at each complex point. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti MumfordUpstream.SmoothCurveFlatFibreClass
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.of ℚ ℚ

abbrev hilbertCurveBase {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) (T : Over S) :
    Over ProjectiveSpace.complexBase :=
  Over.mk (T.hom ≫ k)

abbrev hilbertCurveTotal {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) (X T : Over S) :
    Over ProjectiveSpace.complexBase :=
  Over.mk (Hilbert.Functor.ambientProjection X T ≫ T.hom ≫ k)

def hilbertCurveProjection {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) (X T : Over S) :
    hilbertCurveTotal k X T ⟶ hilbertCurveBase k T :=
  Over.homMk (Hilbert.Functor.ambientProjection X T) rfl

def hilbertCurvePoint {S : Scheme} {k : S ⟶ ProjectiveSpace.complexBase} {T : Over S}
    {b : ProjectiveSpace.complexBase ⟶ S} (hb : b ≫ k = 𝟙 _) (s : Over.mk b ⟶ T) :
    schemeComplexPoints (hilbertCurveBase k T) :=
  Over.homMk s.left (by
    change s.left ≫ T.hom ≫ k = 𝟙 _
    rw [← Category.assoc, s.w]
    exact hb)

def hilbertCurveFibreMap {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) {X T : Over S}
    {b : ProjectiveSpace.complexBase ⟶ S} (hb : b ≫ k = 𝟙 _) (s : Over.mk b ⟶ T)
    (F : Variety) (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap) :
    F.toOver ⟶ hilbertCurveTotal k X T :=
  Over.homMk (e.hom ≫ Hilbert.Functor.ambientMap X s) (by
    change (e.hom ≫ Hilbert.Functor.ambientMap X s) ≫
      Hilbert.Functor.ambientProjection X T ≫ T.hom ≫ k = F.structureMap
    rw [Category.assoc, ← Category.assoc (Hilbert.Functor.ambientMap X s),
      Hilbert.AmbientProjections.ambientMap_projection, Category.assoc,
      ← Category.assoc s.left, s.w]
    change e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) ≫ b ≫ k = F.structureMap
    rw [hb]
    exact (congrArg (fun f => e.hom ≫ f)
      (Category.comp_id (Hilbert.Functor.ambientProjection X (Over.mk b)))).trans he)

theorem hilbertCurveFibreMap_isPullback {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) {X T : Over S}
    {b : ProjectiveSpace.complexBase ⟶ S} (hb : b ≫ k = 𝟙 _) (s : Over.mk b ⟶ T)
    (F : Variety) (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap) :
    IsPullback (hilbertCurveFibreMap k hb s F e he).left F.structureMap
      (hilbertCurveProjection k X T).left (hilbertCurvePoint hb s).left := by
  refine (Hilbert.Functor.ambient_isPullback X s).flip.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · change Hilbert.Functor.ambientMap X s ≫ 𝟙 _ =
      e.inv ≫ e.hom ≫ Hilbert.Functor.ambientMap X s
    rw [e.inv_hom_id_assoc, Category.comp_id]
  · change Hilbert.Functor.ambientProjection X (Over.mk b) ≫ 𝟙 _ = e.inv ≫ F.structureMap
    rw [← he, e.inv_hom_id_assoc, Category.comp_id]
  · change Hilbert.Functor.ambientProjection X T ≫ 𝟙 _ = 𝟙 _ ≫ Hilbert.Functor.ambientProjection X T
    simp
  · change s.left ≫ 𝟙 _ = 𝟙 _ ≫ s.left
    simp

private theorem noetherianClosed {W : Scheme} [IsNoetherian W] (I : W.IdealSheafData) :
    IsNoetherian I.subscheme := by
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  exact ⟨⟩

variable {S : Scheme} (k : S ⟶ ProjectiveSpace.complexBase) {X T H : Over S}
  (Z : Hilbert.Functor.Family X H) (j : T ⟶ H)

abbrev hilbertCurveIdeal : (hilbertCurveTotal k X T).left.IdealSheafData :=
  (Hilbert.Functor.pullbackFamily X j Z).val

def hilbertCurveGlobalClass [IsIntegral (hilbertCurveTotal k X T).left]
    [Smooth (hilbertCurveTotal k X T).hom] [IsNoetherian (hilbertCurveTotal k X T).left]
    [MetrizableSpace (schemeComplexPoints (hilbertCurveTotal k X T))]
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (hilbertCurveTotal k X T).hom) :
    (Betti.Scheme.schemeBettiFunctor Q 4).obj (Opposite.op (hilbertCurveTotal k X T)) := by
  let I := hilbertCurveIdeal k Z j
  let : IsNoetherian I.subscheme := noetherianClosed I
  exact GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass _ 3 2 hn (subschemeCycle _ I 3)

private theorem hilbertCurveFibreIdeal {b : ProjectiveSpace.complexBase ⟶ S}
    (hb : b ≫ k = 𝟙 _) (s : Over.mk b ⟶ T) (F : Variety)
    (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap) :
    (hilbertCurveIdeal k Z j).comap (hilbertCurveFibreMap k hb s F e he).left =
      (Hilbert.Functor.pullbackFamily X (s ≫ j) Z).val.comap e.hom := by
  rw [Hilbert.Functor.pullbackFamily_comp]
  change (hilbertCurveIdeal k Z j).comap (e.hom ≫ Hilbert.Functor.ambientMap X s) =
    ((hilbertCurveIdeal k Z j).comap (Hilbert.Functor.ambientMap X s)).comap e.hom
  exact Scheme.IdealSheafData.comap_comp _ _ _

theorem hilbertCurveGlobalClass_restrict [IsIntegral (hilbertCurveBase k T).left]
    [Smooth (hilbertCurveBase k T).hom] [IsNoetherian (hilbertCurveBase k T).left]
    [IsIntegral (hilbertCurveTotal k X T).left] [Smooth (hilbertCurveTotal k X T).hom]
    [IsNoetherian (hilbertCurveTotal k X T).left]
    [MetrizableSpace (schemeComplexPoints (hilbertCurveTotal k X T))]
    (hT : TranscendenceDimension.schemeTranscendenceDimension (hilbertCurveBase k T).hom = 1)
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (hilbertCurveTotal k X T).hom)
    (hs : Smooth (hilbertCurveProjection k X T).left)
    {b : ProjectiveSpace.complexBase ⟶ S} (hb : b ≫ k = 𝟙 _) (s : Over.mk b ⟶ T)
    (F : Variety) (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap)
    (hF : F.complexDimension = 4)
    (hSupport : SupportsDimensionLE
      (Hilbert.Functor.familyProjection X (Hilbert.Functor.pullbackFamily X (s ≫ j) Z).val) 2) :
    Betti.Scheme.schemeBettiMap Q 4 (hilbertCurveFibreMap k hb s F e he)
        (hilbertCurveGlobalClass k Z j hn) =
      hilbertFibreSurfaceClass b e hF (Hilbert.Functor.pullbackFamily X (s ≫ j) Z) := by
  let I := hilbertCurveIdeal k Z j
  let v := hilbertCurveFibreMap k hb s F e he
  let q := hilbertCurveProjection k X T
  let : IsNoetherian I.subscheme := noetherianClosed I
  let : IsIntegral F.toOver.left := F.property
  let : IsNoetherian F.toOver.left := F.presentation.projective.isNoetherian
  let : IsNoetherian (I.comap v.left).subscheme := noetherianClosed _
  have hFlat : Flat (I.subschemeι ≫ q.left) := (Hilbert.Functor.pullbackFamily X j Z).property.1
  let J := (Hilbert.Functor.pullbackFamily X (s ≫ j) Z).val
  let K := J.comap e.hom
  have hIK : I.comap v.left = K := hilbertCurveFibreIdeal k Z j hb s F e he
  let w : K.subscheme ≅ J.subscheme := J.comapIso e.hom ≪≫ asIso (pullback.snd e.hom J.subschemeι)
  have hw : w.hom ≫ J.subschemeι = K.subschemeι ≫ e.hom := by
    change ((J.comapIso e.hom).hom ≫ pullback.snd e.hom J.subschemeι) ≫ J.subschemeι = _
    rw [Category.assoc, ← pullback.condition, J.comapIso_hom_fst_assoc]
  have hp : w.hom ≫ Hilbert.Functor.familyProjection X J = K.subschemeι ≫ F.structureMap := by
    change w.hom ≫ J.subschemeι ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = _
    rw [← Category.assoc, hw, Category.assoc, he]
  have hK : SupportsDimensionLE (K.subschemeι ≫ F.structureMap) 2 := hp ▸
    supportsDimensionLE_pullback_iso w (Hilbert.Functor.familyProjection X J) 2 hSupport
  have hComp : ∀ C : irreducibleComponents K.subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint F.toOver K C)) F.structureMap ≤ 2 := by
    intro C
    rw [componentPoint, supportDimension_imagePoint]
    exact hK _
  have hV := smoothCurveFlatFibreClass q hT hs I hFlat (hilbertCurvePoint hb s) F v
    (hilbertCurveFibreMap_isPullback k hb s F e he) hn
    (hF.symm.trans F.complexDimension_eq_transcendenceDimension) (hIK.symm ▸ hComp)
  let : IsNoetherian K.subscheme := noetherianClosed K
  have hCycle : subschemeCycle F.toOver (I.comap v.left) 2 = subschemeCycle F.toOver K 2 := by
    congr 1
  rw [hCycle] at hV
  exact hV

#print axioms hilbertCurveFibreMap_isPullback
#print axioms hilbertCurveGlobalClass_restrict

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
