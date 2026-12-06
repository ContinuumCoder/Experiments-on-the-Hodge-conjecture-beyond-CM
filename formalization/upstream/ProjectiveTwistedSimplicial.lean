import MumfordUpstream.ProjectiveTwistedImage
import MumfordUpstream.ProjectiveTwistedPullback
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.InducedCategory

/-! Ordinary and twisted-image total complexes of projective simplicial
schemes, with the latter exact by columnwise Kähler acyclicity. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory CategoryTheory.Limits Opposite
open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2800000

abbrev SmoothProjectiveSchemeCat := InducedCategory _
  SmoothProjectivePresentation.toOver

variable {X Y : SmoothProjectivePresentation} (f : X.toOver ⟶ Y.toOver)

theorem componentSmoothPullback_mem_twistedImage (n : ℕ) (a : twistedImage Y n) :
    componentSmoothPullback f n a.val ∈ twistedImage X n := by
  cases n with
  | zero =>
    have ha : a.val = 0 := (Submodule.mem_bot ℂ).mp a.property
    rw [ha, map_zero]
    exact (twistedImage X 0).zero_mem
  | succ n =>
    obtain ⟨b,hb⟩ := a.property
    exact ⟨componentSmoothPullback f n b, by
      rw [← componentSmoothPullback_twistedDifferential, hb]⟩

def twistedImagePullback (n : ℕ) : twistedImage Y n →ₗ[ℂ] twistedImage X n :=
  ((componentSmoothPullback f n).comp (twistedImage Y n).subtype).codRestrict _
    (componentSmoothPullback_mem_twistedImage f n)

def twistedImageCochainPullback : twistedImageComplex Y ⟶ twistedImageComplex X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (twistedImagePullback f n)) (fun n => by
    rw [twistedImageComplex_d, twistedImageComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (componentSmoothPullback_d f n a.val).symm)

def componentDeRhamCochainPullback : Y.componentDeRhamComplex ⟶ X.componentDeRhamComplex :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (componentSmoothPullback f n)) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change X.componentDeRhamComplex.d n (n+1) (componentSmoothPullback f n a) =
      componentSmoothPullback f (n+1) (Y.componentDeRhamComplex.d n (n+1) a)
    rw [X.componentDeRhamComplex_d_apply, Y.componentDeRhamComplex_d_apply]
    exact (componentSmoothPullback_d f n a).symm)

def twistedImageCochainInclusion (X : SmoothProjectivePresentation) :
    twistedImageComplex X ⟶ X.componentDeRhamComplex :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (twistedImage X n).subtype) (fun n => by
    rw [twistedImageComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change X.componentDeRhamComplex.d n (n+1) a.val = (twistedImageD X n a).val
    rw [X.componentDeRhamComplex_d_apply]
    rfl)

def twistedImageFunctor : SmoothProjectiveSchemeCatᵒᵖ ⥤ CochainComplex (ModuleCat ℂ) ℕ where
  obj X := twistedImageComplex X.unop
  map f := twistedImageCochainPullback f.unop.hom
  map_id X := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (componentSmoothPullback_id X.unop n a.val)
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (componentSmoothPullback_comp g.unop.hom f.unop.hom n a.val)

def componentDeRhamFunctor : SmoothProjectiveSchemeCatᵒᵖ ⥤ CochainComplex (ModuleCat ℂ) ℕ where
  obj X := X.unop.componentDeRhamComplex
  map f := componentDeRhamCochainPullback f.unop.hom
  map_id X := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact componentSmoothPullback_id X.unop n
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact componentSmoothPullback_comp g.unop.hom f.unop.hom n

def twistedImageInclusion : twistedImageFunctor ⟶ componentDeRhamFunctor where
  app X := twistedImageCochainInclusion X.unop
  naturality := by
    intro X Y f
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

variable (S : SimplicialObject SmoothProjectiveSchemeCat)

abbrev twistedImageDoubleComplex :
    HomologicalComplex₂ (ModuleCat ℂ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (_root_.AlgebraicTopology.alternatingCofaceMapComplex _).obj (S.rightOp ⋙ twistedImageFunctor)

abbrev projectiveDeRhamDoubleComplex :
    HomologicalComplex₂ (ModuleCat ℂ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (_root_.AlgebraicTopology.alternatingCofaceMapComplex _).obj (S.rightOp ⋙ componentDeRhamFunctor)

def twistedImageDoubleInclusion : twistedImageDoubleComplex S ⟶ projectiveDeRhamDoubleComplex S :=
  (_root_.AlgebraicTopology.alternatingCofaceMapComplex _).map
    { app := fun j => twistedImageInclusion.app (S.rightOp.obj j)
      naturality := fun _ _ h => twistedImageInclusion.naturality (S.rightOp.map h) }

theorem twistedImageTotal_exactAt (n : ℕ) :
    ((twistedImageDoubleComplex S).total (ComplexShape.up ℕ)).ExactAt n := by
  let K := twistedImageDoubleComplex S
  let z : HomologicalComplex₂ (ModuleCat ℂ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    HomologicalComplex.zero
  have hzObj : IsZero z := HomologicalComplex.isZero_zero
  let φ : z ⟶ K := 0
  have hColumn (p : ℕ) : QuasiIso (φ.f p) := by
    apply (quasiIso_iff _).mpr
    intro q
    have hz : (z.X p).ExactAt q := by
      apply HomologicalComplex.ExactAt.of_isZero
      exact (HomologicalComplex.eval _ _ q).map_isZero
        ((HomologicalComplex.eval _ _ p).map_isZero hzObj)
    apply (quasiIsoAt_iff_exactAt _ q hz).mpr
    let V : SmoothProjectivePresentation := S.obj (op (SimplexCategory.mk p))
    change (twistedImageComplex V).ExactAt q
    let : ∀ c : irreducibleComponents V.carrier, MeasurableSpace (V.componentVariety c).analyticSpace :=
      fun _ => borel _
    let : ∀ c : irreducibleComponents V.carrier, BorelSpace (V.componentVariety c).analyticSpace :=
      fun _ => ⟨rfl⟩
    exact twistedImageComplex_exactAt V q
  have hTotal := DoubleComplex.total_map_quasiIso_of_columns φ hColumn
  have hz : (z.total (ComplexShape.up ℕ)).ExactAt n := by
    apply HomologicalComplex.ExactAt.of_isZero
    let T := (z.total (ComplexShape.up ℕ)).X n
    have hId : 𝟙 T = 0 := by
      apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      have hP : IsZero ((z.X p).X q) :=
        (HomologicalComplex.eval _ _ q).map_isZero ((HomologicalComplex.eval _ _ p).map_isZero hzObj)
      exact hP.eq_of_src _ _
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => ?_⟩
    have hX : x = 0 := ConcreteCategory.congr_hom hId x
    have hY : y = 0 := ConcreteCategory.congr_hom hId y
    exact hX.trans hY.symm
  exact (quasiIsoAt_iff_exactAt _ n hz).mp (hTotal.quasiIsoAt n)

#print axioms componentDeRhamFunctor
#print axioms twistedImageDoubleInclusion
#print axioms twistedImageTotal_exactAt

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
