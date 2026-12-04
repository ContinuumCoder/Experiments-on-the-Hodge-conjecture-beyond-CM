import MumfordUpstream.LocalSystemTransportNaturality
import MumfordUpstream.RationalOpenSheafification

/-! Parallel transport for an open restriction of rational local systems,
on the ordinary sheaf stalks. -/

namespace MumfordUpstream.LocalSystemOpenTransport

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.LocalSystemKernel Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.LocalSystemTransportNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.{0} ℚ
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

variable {A B : TopCat.{0}} {b : A ⟶ B} (hb : IsOpenEmbedding b)
  (F : RationalSheaves B) (G : RationalSheaves A) (e : (rationalOpenPullback hb).obj F ≅ G)

def openTransportStalkIso (x : A) : (ST (b x)).obj F ≅ (ST x).obj G :=
  rationalOpenPullbackStalkIso hb F x ≪≫ (ST x).mapIso e

private theorem openTransportStalkIso_germ (U : Opens A) (x : A) (hx : x ∈ U) :
    germ F.obj (hb.functor.obj U) (b x) ⟨x,hx,rfl⟩ ≫ (openTransportStalkIso hb F G e x).hom =
      e.hom.hom.app (op U) ≫ germ G.obj U x hx := by
  change germ F.obj (hb.functor.obj U) (b x) _ ≫
    ((rationalOpenPullbackStalkIso hb F x).hom ≫ (ST x).map e.hom) = _
  rw [← Category.assoc,rationalOpenPullbackStalkIso_germ]
  exact stalkFunctor_map_germ U x hx e.hom.hom

variable (hF : HasLocalGermBasis F)
  (T : LocalSystemPathTransport F) (T' : LocalSystemPathTransport G)
  (hT : IsLocalSectionTransport T) (hT' : IsLocalSectionTransport T')

private abbrev reverseStalk (x : A) := (openTransportStalkIso hb F G e x).inv.hom

include hF hT hT' in
/-- Continuation of germs is compatible with restricting a local
system along an open embedding. -/
theorem transport_natural_open {x y : A} (p : Path.Homotopic.Quotient x y) (a : (ST x).obj G) :
    (openTransportStalkIso hb F G e y).inv (T'.along p a) =
      T.along (p.map b.hom) ((openTransportStalkIso hb F G e x).inv a) := by
  have hLocal : LocallyNaturalTransport b.hom T' T (reverseStalk hb F G e) := by
    intro x₀
    let W := hb.functor.obj (⊤ : Opens A)
    have hxW : b x₀ ∈ W := ⟨x₀,trivial,rfl⟩
    obtain ⟨V,hxV,hVW,hV⟩ := hF (b x₀) W hxW
    let U := (Opens.map b).obj V
    let Z := hb.functor.obj U
    have hZ : Z = V := by
      apply Opens.ext
      apply Set.ext
      intro y
      change y ∈ b '' U ↔ y ∈ V
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hy
        obtain ⟨a,_,rfl⟩ := hVW hy
        exact ⟨a,hy,rfl⟩
    have hIsGood (O : Opens B) (hO : O = V) (y : B) (hy : y ∈ O) : IsIso (germ F.obj O y hy) := by
      subst O
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hV y hy)
    have hFI (y : B) (hy : y ∈ Z) : IsIso (germ F.obj Z y hy) := hIsGood Z hZ y hy
    let d : C(U,Z) := ⟨fun x => ⟨b x.val,⟨x.val,x.property,rfl⟩⟩,
      (b.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let eU := e.hom.hom.app (op U)
    have hGI (y : A) (hy : y ∈ U) : IsIso (germ G.obj U y hy) := by
      let : IsIso (germ F.obj Z (b y) ⟨y,hy,rfl⟩) := hFI (b y) ⟨y,hy,rfl⟩
      have hcomp : IsIso (eU ≫ germ G.obj U y hy) := by
        rw [← openTransportStalkIso_germ hb F G e U y hy]
        infer_instance
      let : IsIso eU := (((TopCat.Sheaf.forget Q A).mapIso e).app (op U)).isIso_hom
      exact (isIso_comp_left_iff eU (germ G.obj U y hy)).mp hcomp
    have hGerm (y : U) (v : F.obj.obj (op Z)) :
        (openTransportStalkIso hb F G e y.val).inv (germ G.obj U y.val y.property (eU v)) =
          germ F.obj Z (b y.val) (d y).property v := by
      let k := openTransportStalkIso hb F G e y.val
      let v' := germ F.obj Z (b y.val) (d y).property v
      have ht := ConcreteCategory.congr_hom (openTransportStalkIso_germ hb F G e U y.val y.property) v
      exact ((congrArg k.inv ht).symm.trans
        (ConcreteCategory.congr_hom k.hom_inv_id v'))
    refine ⟨U,hxV,fun x y q c => ?_⟩
    obtain ⟨v,hv⟩ := (ConcreteCategory.bijective_of_isIso
      (germ F.obj Z (b x.val) (d x).property)).surjective ((openTransportStalkIso hb F G e x.val).inv c)
    have hc : germ G.obj U x.val x.property (eU v) = c := by
      apply (ConcreteCategory.bijective_of_isIso (openTransportStalkIso hb F G e x.val).inv).injective
      exact (hGerm x v).trans hv
    have hq : (q.map d).map Z.inclusion'.hom = (q.map U.inclusion'.hom).map b.hom := by
      rw [quotientMap_comp,quotientMap_comp]
      rfl
    rw [← hc,hT' U hGI x y q (eU v)]
    change (openTransportStalkIso hb F G e y.val).inv
        (germ G.obj U y.val y.property (eU v)) =
      T.along ((q.map U.inclusion'.hom).map b.hom) ((openTransportStalkIso hb F G e x.val).inv
        (germ G.obj U x.val x.property (eU v)))
    rw [hGerm x,hGerm y,← hq]
    exact (hT Z hFI (d x) (d y) (q.map d) v).symm
  exact transport_natural_of_local b.hom T' T (reverseStalk hb F G e) hLocal p a

section Monodromy

theorem transportPath_map {A B : TopCat.{0}} (b : A ⟶ B) (x : A) (p : FundamentalGroup A x) :
    (FundamentalGroup.map b.hom x p).toPath = p.toPath.map b.hom := rfl

/-- The action of the fundamental group defined by the given continuation
of local sections. -/
def transportMonodromy {S : TopCat.{0}} {L : RationalSheaves S} (D : LocalSystemPathTransport L)
    (x : S) : FundamentalGroup S x →* ((ST x).obj L ≃ₗ[ℚ] (ST x).obj L) where
  toFun p := D.along p.toPath
  map_one' := by
    ext a
    exact D.along_refl x a
  map_mul' p q := by
    ext a
    exact D.along_trans q.toPath p.toPath a

def conjugateLinearAutomorphism {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ M] [Module ℚ N]
    (e : M ≃ₗ[ℚ] N) : (M ≃ₗ[ℚ] M) →* (N ≃ₗ[ℚ] N) where
  toFun a := e.symm.trans (a.trans e)
  map_one' := by
    ext x
    exact e.apply_symm_apply x
  map_mul' a b := by
    ext x
    change e (a (b (e.symm x))) = e (a (e.symm (e (b (e.symm x)))))
    rw [e.symm_apply_apply]

def openTransportMonodromyOnStalk (x : A) :
    FundamentalGroup B (b x) →* ((ST x).obj G ≃ₗ[ℚ] (ST x).obj G) :=
  (conjugateLinearAutomorphism (openTransportStalkIso hb F G e x).toLinearEquiv).comp
    (transportMonodromy T (b x))

include hF hT hT' in
theorem transportMonodromy_natural_open (x : A) :
    transportMonodromy T' x = (openTransportMonodromyOnStalk hb F G e T x).comp (FundamentalGroup.map b.hom x) := by
  apply MonoidHom.ext
  intro p
  apply LinearEquiv.ext
  intro a
  let k := openTransportStalkIso hb F G e x
  apply (ConcreteCategory.bijective_of_isIso k.inv).injective
  have hn := transport_natural_open hb F G e hF T T' hT hT' p.toPath a
  change k.inv (T'.along p.toPath a) =
    k.inv (k.hom (T.along (p.toPath.map b.hom) (k.inv a)))
  exact hn.trans (ConcreteCategory.congr_hom k.hom_inv_id _).symm

end Monodromy

#print axioms transport_natural_open
#print axioms transportMonodromy_natural_open

end
end MumfordUpstream.LocalSystemOpenTransport
