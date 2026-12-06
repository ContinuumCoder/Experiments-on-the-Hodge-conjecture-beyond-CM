import Mumford.RationalLocalSystemTransport
import Mumford.SheafMorphismFromStalks
import MumfordUpstream.LocalSystemPathTransport

/-! The stalk functor for rational local systems and its monodromy. -/

namespace MumfordUpstream.RationalLocalSystemMonodromy

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open Mumford.LocalSystemKernel Mumford.RationalLocalSystemTransport
open Mumford.SheafMorphismFromStalks

noncomputable section

private abbrev ST {X : TopCat.{0}} (x : X) := rationalStalkFunctor x

def pathTransport {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    (F : RationalSheaves X) (hF : HasLocalGermBasis F) : LocalSystemPathTransport F where
  along := linearTransport F hF
  along_refl := linearTransport_refl F hF
  along_trans := linearTransport_trans F hF

theorem pathTransport_continuation {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    (F : RationalSheaves X) (hF : HasLocalGermBasis F) :
    CurveProjectiveHilbertFamilies.IsLocalSectionTransport (pathTransport F hF) :=
  linearTransport_local_section hF

private theorem linearTransport_symm {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    (F : RationalSheaves X) (hF : HasLocalGermBasis F) {x y : X}
    (p : Path.Homotopic.Quotient x y) (v : (ST y).obj F) :
    linearTransport F hF p.symm v = (linearTransport F hF p).symm v := by
  apply (linearTransport F hF p).injective
  rw [LinearEquiv.apply_symm_apply, ← linearTransport_trans, Path.Homotopic.Quotient.symm_trans,
    linearTransport_refl]

def representation {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    (s : X) (F : RationalSheaves X) (hF : HasLocalGermBasis F) :
    FundamentalGroup X s →* ((ST s).obj F ≃ₗ[ℚ] (ST s).obj F) where
  toFun p := linearTransport F hF p.toPath
  map_one' := LinearEquiv.ext fun v => linearTransport_refl F hF s v
  map_mul' p q := LinearEquiv.ext fun v => linearTransport_trans F hF q.toPath p.toPath v

private theorem exists_of_equivariance {X : TopCat.{0}} [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (s : X) {F G : RationalSheaves X}
    (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
    (a : (ST s).obj F →ₗ[ℚ] (ST s).obj G)
    (ha : ∀ p v, a (representation s F hF p v) = representation s G hG p (a v)) :
    ∃ f : F ⟶ G, ((ST s).map f).hom = a := by
  let q (x : X) := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s x)
  let TF {x y : X} (p : Path.Homotopic.Quotient x y) := linearTransport F hF p
  let TG {x y : X} (p : Path.Homotopic.Quotient x y) := linearTransport G hG p
  let b (x : X) : (ST x).obj F →ₗ[ℚ] (ST x).obj G :=
    (TG (q x)).toLinearMap.comp (a.comp (TF (q x)).symm.toLinearMap)
  have hb (x : X) (v : (ST x).obj F) :
      b x v = TG (q x) (a (TF (q x).symm v)) := by
    change TG (q x) (a ((TF (q x)).symm v)) = _
    rw [linearTransport_symm F hF]
  have hbPath {x y : X} (p : Path.Homotopic.Quotient x y) (v : (ST x).obj F) :
      b y (TF p v) = TG p (b x v) := by
    have hv : TF (q x) (TF (q x).symm v) = v := by
      rw [linearTransport_symm F hF]
      exact LinearEquiv.apply_symm_apply _ _
    have h := ha (FundamentalGroup.fromPath ((q x).trans (p.trans (q y).symm)))
      (TF (q x).symm v)
    change a (TF ((q x).trans (p.trans (q y).symm)) (TF (q x).symm v)) =
      TG ((q x).trans (p.trans (q y).symm)) (a (TF (q x).symm v)) at h
    have h' : a (TF (q y).symm (TF p v)) = TG (q y).symm (TG p (TG (q x) (a (TF (q x).symm v)))) := by
      simpa only [TF, TG, linearTransport_trans, hv] using h
    rw [hb y, hb x, h']
    rw [linearTransport_symm G hG]
    exact LinearEquiv.apply_symm_apply _ _
  have hLoc : LocallySection b := by
    intro U v x hx
    obtain ⟨W, hxW, hWU, hWpath, hW⟩ := commonPathConnectedGermBasis hF hG x U hx
    let _ : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.mp hWpath
    have hIsoF (y : X) (hy : y ∈ W) : IsIso (germ F.obj W y hy) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hW y hy).1
    have hIsoG (y : X) (hy : y ∈ W) : IsIso (germ G.obj W y hy) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hW y hy).2
    let v' := F.obj.map (homOfLE hWU).op v
    obtain ⟨w, hw⟩ := (hW x hxW).2.surjective (b x (germ F.obj W x hxW v'))
    refine ⟨W, hxW, hWU, w, fun y hy => ?_⟩
    let x' : W := ⟨x, hxW⟩
    let y' : W := ⟨y, hy⟩
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x' y')
    let p' : Path.Homotopic.Quotient x y := p.map ⟨Subtype.val, continuous_subtype_val⟩
    have hf : TF p' (germ F.obj W x hxW v') = germ F.obj W y hy v' :=
      linearTransport_local_section hF W hIsoF x' y' p v'
    have hg : TG p' (germ G.obj W x hxW w) = germ G.obj W y hy w :=
      linearTransport_local_section hG W hIsoG x' y' p w
    rw [← germ_res_apply F.obj (homOfLE hWU) y hy v]
    change germ G.obj W y hy w = b y (germ F.obj W y hy v')
    exact hg.symm.trans ((congrArg (fun t => TG p' t) hw).trans
      ((hbPath p' _).symm.trans (congrArg (b y) hf)))
  obtain ⟨f, hf⟩ := exists_sheafMorphism b hLoc
  refine ⟨f, (hf s).trans ?_⟩
  apply LinearMap.ext
  intro v
  have h := ha (FundamentalGroup.fromPath (q s)) ((TF (q s)).symm v)
  change a (TF (q s) ((TF (q s)).symm v)) = TG (q s) (a ((TF (q s)).symm v)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- A sheaf morphism is precisely an equivariant map on the chosen stalk. -/
def stalkMonodromy {X : TopCat.{0}} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (s : X) : StalkMonodromyFullFaithful X s where
  representation := representation s
  intertwines hF hG f p := linearTransport_natural hF hG f p.toPath
  full hF hG a := exists_of_equivariance s hF hG a
  faithful hF hG _ _ := hom_ext_of_one_stalk hF hG s

theorem stalkMonodromy_loop {X : TopCat.{0}} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (s : X) (F : RationalSheaves X) (hF : HasLocalGermBasis F) (p : FundamentalGroup X s) :
    (stalkMonodromy s).representation F hF p = (pathTransport F hF).along p.toPath := rfl

#print axioms pathTransport_continuation
#print axioms stalkMonodromy

end

end MumfordUpstream.RationalLocalSystemMonodromy
