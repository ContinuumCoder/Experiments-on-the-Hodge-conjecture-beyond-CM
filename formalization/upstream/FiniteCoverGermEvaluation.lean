import MumfordUpstream.FiniteCoverLocalSystem
import MumfordUpstream.RationalLocalSystemMonodromy
import Mumford.RationalLocalSystemTransport
import Mumford.CoveringPathTransport

/-! Evaluation of a germ of a pushed-forward constant sheaf on a covering fibre. -/

namespace MumfordUpstream.FiniteCoverGermEvaluation

open CategoryTheory Filter Limits Opposite Set TopologicalSpace TopCat.Presheaf
open Mumford.ConstantModuleAcyclic Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open Mumford.SimplyConnectedLocalSheaf Mumford.EtaleGermTransport
open Mumford.RationalLocalSystemTransport Mumford.CoveringPathTransport
open scoped Topology unitInterval

noncomputable section

private abbrev Q := ModuleCat.{0} ℚ
private abbrev Q₀ := ModuleCat.of ℚ ℚ

private abbrev P {E X : TopCat.{0}} (f : E ⟶ X) : X.Presheaf Q :=
  ((rationalSheafPushforward f).obj (constantRationalSheaf E)).obj

private def sectionsIso {E X : TopCat.{0}} (f : E ⟶ X) :
    P f ≅ ((rationalSheafPushforward f).obj (coefficientLocallyConstantSheaf Q₀ E)).obj :=
  (sheafToPresheaf (Opens.grothendieckTopology X) Q).mapIso
    ((rationalSheafPushforward f).mapIso (constantModuleIso E Q₀))

private def localSection {E X : TopCat.{0}} (f : E ⟶ X) (U : Opens X) (v : (P f).obj (op U)) :
    LocallyConstant ((Opens.map f).obj U) ℚ := (sectionsIso f).hom.app (op U) v

private theorem localSection_restrict {E X : TopCat.{0}} (f : E ⟶ X) {U W : Opens X}
    (i : W ⟶ U) (v : (P f).obj (op U)) (e : E) (he : f e ∈ W) :
    localSection f W ((P f).map i.op v) ⟨e, he⟩ = localSection f U v ⟨e, i.le he⟩ := by
  have h := ConcreteCategory.congr_hom ((sectionsIso f).hom.naturality i.op) v
  exact congrArg (fun s : LocallyConstant ((Opens.map f).obj W) ℚ => s ⟨e,he⟩) h

private theorem exists_value {E X : TopCat.{0}} (f : E ⟶ X) (e : E) (a : (P f).stalk (f e)) :
    ∃ r : ℚ, ∀ (U : Opens X) (he : f e ∈ U) (v : (P f).obj (op U)),
      (P f).germ U (f e) he v = a → localSection f U v ⟨e, he⟩ = r := by
  obtain ⟨V, heV, w, hw⟩ := (P f).exists_germ_eq a
  refine ⟨localSection f V w ⟨e, heV⟩, fun U heU v hv => ?_⟩
  obtain ⟨W, heW, iU, iV, hw⟩ := (P f).germ_eq _ heU heV v w (hv.trans hw.symm)
  rw [← localSection_restrict f iU v e heW, ← localSection_restrict f iV w e heW, hw]

private def evaluate {E X : TopCat.{0}} (f : E ⟶ X) (e : E) (a : (P f).stalk (f e)) : ℚ :=
  (exists_value f e a).choose

private theorem evaluate_germ {E X : TopCat.{0}} (f : E ⟶ X) (e : E) (U : Opens X)
    (he : f e ∈ U) (v : (P f).obj (op U)) :
    evaluate f e ((P f).germ U (f e) he v) = localSection f U v ⟨e, he⟩ :=
  ((exists_value f e _).choose_spec U he v rfl).symm

private abbrev Paired {E X : TopCat.{0}} (f : E ⟶ X) :=
  {q : E × (P f).EtaleSpace // q.2.base = f q.1}

private def evaluatePair {E X : TopCat.{0}} (f : E ⟶ X) (q : Paired f) : ℚ :=
  evaluate f q.val.1 (q.property ▸ q.val.2.germ)

private theorem evaluatePair_germ {E X : TopCat.{0}} (f : E ⟶ X) (q : Paired f) (U : Opens X)
    (h : q.val.2.base ∈ U) (v : (P f).obj (op U))
    (hv : q.val.2.germ = (P f).germ U q.val.2.base h v) :
    evaluatePair f q = localSection f U v
      ⟨q.val.1, show f q.val.1 ∈ U from q.property ▸ h⟩ := by
  rcases q with ⟨⟨e,⟨x,a⟩⟩,hq⟩
  change x = f e at hq
  subst x
  change a = (P f).germ U (f e) h v at hv
  exact (congrArg (evaluate f e) hv).trans (evaluate_germ f e U h v)

private theorem evaluatePair_isLocallyConstant {E X : TopCat.{0}} (f : E ⟶ X) :
    IsLocallyConstant (evaluatePair f) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun q => ?_
  obtain ⟨U, hU, v, hv⟩ := (P f).exists_germ_eq q.val.2.germ
  have hG := (continuous_snd.comp continuous_subtype_val : Continuous fun r : Paired f => r.val.2)
    |>.continuousAt (x := q)
    |>.eventually (q.val.2.eventually_nhds hU v hv)
  let u := localSection f U v
  let x : (Opens.map f).obj U := ⟨q.val.1, show f q.val.1 ∈ U from q.property ▸ hU⟩
  have hloc := u.isLocallyConstant.eventually_eq x
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hloc
  obtain ⟨O, hOo, hO⟩ := isOpen_induced_iff.mp hVo
  have hqO : q.val.1 ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rw [hO]
    exact hxV
  have hE : ∀ᶠ r : Paired f in 𝓝 q, r.val.1 ∈ O :=
    (continuous_fst.comp continuous_subtype_val : Continuous fun r : Paired f => r.val.1)
      |>.continuousAt (x := q) |>.eventually (hOo.mem_nhds hqO)
  filter_upwards [hG, hE] with r hrG hrE
  obtain ⟨hrU, hr⟩ := hrG
  have hrV : (⟨r.val.1, show f r.val.1 ∈ U from r.property ▸ hrU⟩ : (Opens.map f).obj U) ∈ V := by
    rw [← hO]
    exact hrE
  exact (evaluatePair_germ f r U hrU v hr).trans
    ((hV hrV).trans (evaluatePair_germ f q U hU v hv.symm).symm)

private def evaluateFibre {E X : TopCat.{0}} (f : E ⟶ X) (x : X) (a : (P f).stalk x) :
    (f ⁻¹' ({x} : Set X)) → ℚ :=
  fun e => evaluate f e ((show f e = x from e.property).symm ▸ a)

private theorem evaluateFibre_germ {E X : TopCat.{0}} (f : E ⟶ X) (x : X)
    (U : Opens X) (hx : x ∈ U) (v : (P f).obj (op U)) (e : f ⁻¹' ({x} : Set X)) :
    evaluateFibre f x ((P f).germ U x hx v) e =
      localSection f U v ⟨e, show f e ∈ U from (show f e = x from e.property).symm ▸ hx⟩ := by
  obtain ⟨e, he⟩ := e
  change f e = x at he
  subst x
  exact evaluate_germ f e U hx v

private theorem evaluateFibre_injective {E X : TopCat.{0}} [LocallyConnectedSpace X]
    (f : E ⟶ X) (hf : IsCoveringMap f) (x : X) : Function.Injective (evaluateFibre f x) := by
  intro a b hab
  obtain ⟨U, hxU, u, rfl⟩ := (P f).exists_germ_eq a
  obtain ⟨V, hxV, v, rfl⟩ := (P f).exists_germ_eq b
  obtain ⟨_, C₀, hxC, hC, _, e, he⟩ := hf x
  let C : Opens X := ⟨C₀, hC⟩
  let W : Opens X := ⟨connectedComponentIn ((C ⊓ (U ⊓ V) : Opens X) : Set X) x,
    (C ⊓ (U ⊓ V) : Opens X).isOpen.connectedComponentIn⟩
  have hxW : x ∈ W := mem_connectedComponentIn ⟨hxC, hxU, hxV⟩
  have hW : W ≤ C ⊓ (U ⊓ V) := connectedComponentIn_subset _ _
  have hWC : W ≤ C := hW.trans inf_le_left
  let iU : W ⟶ U := homOfLE (hW.trans (inf_le_right.trans inf_le_left))
  let iV : W ⟶ V := homOfLE (hW.trans (inf_le_right.trans inf_le_right))
  let u' := (P f).map iU.op u
  let v' := (P f).map iV.op v
  have hvW : evaluateFibre f x ((P f).germ W x hxW u') =
      evaluateFibre f x ((P f).germ W x hxW v') := by
    dsimp only [u', v']
    rw [germ_res_apply, germ_res_apply]
    exact hab
  have hvx (y : ((Opens.map f).obj W)) (hy : f y = x) :
      localSection f W u' y = localSection f W v' y := by
    let z : f ⁻¹' ({x} : Set X) := ⟨y.val, hy⟩
    exact (evaluateFibre_germ f x W hxW u' z).symm.trans
      ((congrFun hvW z).trans (evaluateFibre_germ f x W hxW v' z))
  let _ : PreconnectedSpace W := (isPreconnected_iff_preconnectedSpace).1 isPreconnected_connectedComponentIn
  let D := f ⁻¹' ({x} : Set X)
  have hback (z : C × D) : f (e.symm z).val = z.1.val := (he (e.symm z)).symm.trans (by simp)
  let slice (i : D) : C(W, ((Opens.map f).obj W)) :=
    { toFun := fun y => ⟨(e.symm (⟨y.val, hWC y.property⟩, i)).val,
        show f (e.symm (⟨y.val, hWC y.property⟩, i)).val ∈ W from
          (hback (⟨y.val, hWC y.property⟩, i)).symm ▸ y.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)) }
  have hfg : u' = v' := by
    apply (ConcreteCategory.bijective_of_isIso ((sectionsIso f).hom.app (op W))).injective
    apply LocallyConstant.ext
    intro y
    change localSection f W u' y = localSection f W v' y
    let yC : f ⁻¹' C₀ := ⟨y.val, hWC y.property⟩
    let i : D := (e yC).2
    let z : W := ⟨f y.val, y.property⟩
    let x' : W := ⟨x, hxW⟩
    have hy : slice i z = y := by
      apply Subtype.ext
      have hfirst : (⟨f y.val, hWC y.property⟩ : C) = (e yC).1 := Subtype.ext (he yC).symm
      change (e.symm (⟨f y.val, hWC y.property⟩, (e yC).2)).val = y.val
      rw [hfirst, Prod.eta]
      exact congrArg Subtype.val (e.symm_apply_apply yC)
    let α := LocallyConstant.comap (slice i) (localSection f W u')
    let β := LocallyConstant.comap (slice i) (localSection f W v')
    have hα := congrArg (fun a : LocallyConstant W ℚ => a z) (α.eq_const x')
    have hβ := congrArg (fun b : LocallyConstant W ℚ => b z) (β.eq_const x')
    have hz : f (slice i x') = x := hback (⟨x, hWC hxW⟩, i)
    have heq := hα.trans ((hvx (slice i x') hz).trans hβ.symm)
    change localSection f W u' (slice i z) = localSection f W v' (slice i z) at heq
    rwa [hy] at heq
  have hg := congrArg (fun s => (P f).germ W x hxW s) hfg
  dsimp only [u', v'] at hg
  rw [germ_res_apply, germ_res_apply] at hg
  exact hg

private theorem evaluatePair_on_fibre {E X : TopCat.{0}} (f : E ⟶ X) (x : X)
    (a : (P f).stalk x) (e : f ⁻¹' ({x} : Set X)) :
    evaluatePair f ⟨(e.val, ⟨x,a⟩), (show f e = x from e.property).symm⟩ =
      evaluateFibre f x a e := rfl

private theorem evaluateFibre_transport {E X : TopCat.{0}} [LocallyConnectedSpace X]
    (f : E ⟶ X) (hf : IsCoveringMap f)
    (H : HasLocalGermBasis ((rationalSheafPushforward f).obj (constantRationalSheaf E)))
    {s t : X} (p : Path.Homotopic.Quotient s t) (a : (P f).stalk s) (e : f ⁻¹' ({s} : Set X)) :
    evaluateFibre f t (linearTransport _ H p a) (transport hf p e) = evaluateFibre f s a e := by
  obtain ⟨γ⟩ := p
  let start := stalkEquivFibre (P f) s a
  let cov := EtaleSpace.isCoveringMap_base (F := P f) H.hasLocalGermCharts
  have he : γ 0 = f e := γ.source.trans e.property.symm
  have hs : γ 0 = start.val.base := γ.source
  let liftE := hf.liftPath γ e he
  let liftD := cov.liftPath γ start hs
  have hlE : f ∘ liftE = γ := hf.liftPath_lifts γ e he
  have hlD : EtaleSpace.base ∘ liftD = γ := cov.liftPath_lifts γ start hs
  have hE0 : liftE 0 = e := hf.liftPath_zero γ e he
  have hD0 : liftD 0 = start := cov.liftPath_zero γ start hs
  let pair : C(I, Paired f) :=
    ⟨fun u => ⟨(liftE u,liftD u),(congrFun hlD u).trans (congrFun hlE u).symm⟩,
      (liftE.continuous.prodMk liftD.continuous).subtype_mk _⟩
  let endE := transport hf (Path.Homotopic.Quotient.mk γ) e
  let endD := transport cov (Path.Homotopic.Quotient.mk γ) start
  let endA : (P f).stalk t := linearTransport _ H (Path.Homotopic.Quotient.mk γ) a
  have hEndA : (⟨t,endA⟩ : (P f).EtaleSpace) = endD.val :=
    congrArg Subtype.val ((stalkEquivFibre (P f) t).apply_symm_apply endD)
  have h0 : pair 0 = ⟨(e.val,⟨s,a⟩),(show f e = s from e.property).symm⟩ :=
    Subtype.ext (Prod.ext hE0 hD0)
  have h1 : pair 1 = ⟨(endE.val,⟨t,endA⟩),(show f endE = t from endE.property).symm⟩ :=
    Subtype.ext (Prod.ext (transport_eq_apply_one hf hlE hE0).symm
      ((transport_eq_apply_one cov hlD hD0).symm.trans hEndA.symm))
  have hlocal := (evaluatePair_isLocallyConstant f).comp_continuous pair.continuous
  have h := congrFun (hlocal.eq_const 0) 1
  change evaluatePair f (pair 1) = evaluatePair f (pair 0) at h
  rw [h1, h0] at h
  exact (evaluatePair_on_fibre f t endA endE).symm.trans (h.trans (evaluatePair_on_fibre f s a e))

/-- Continuation in the direct image of the constant sheaf factors
through permutations of the finite geometric fibre. -/
theorem finiteCoverMonodromy {X : TopCat.{0}} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (s : X) {E : TopCat.{0}} (f : E ⟶ X) (hf : IsCoveringMap f)
    (hfin : ∀ x : X, (f ⁻¹' ({x} : Set X)).Finite)
    (H : HasLocalGermBasis ((rationalSheafPushforward f).obj (constantRationalSheaf E))) :
    (Set.range ((RationalLocalSystemMonodromy.stalkMonodromy s).representation _ H)).Finite := by
  classical
  let F := (rationalSheafPushforward f).obj (constantRationalSheaf E)
  let ρ := (RationalLocalSystemMonodromy.stalkMonodromy s).representation F H
  let D := f ⁻¹' ({s} : Set X)
  let _ : Finite D := hfin s
  let repres (z : Set.range ρ) := z.property.choose
  have hRep (z : Set.range ρ) : ρ (repres z) = z.val := z.property.choose_spec
  let encode (z : Set.range ρ) : D → D := transport hf (repres z).toPath
  have hi : Function.Injective encode := by
    intro u v huv
    apply Subtype.ext
    rw [← hRep u, ← hRep v]
    apply LinearEquiv.ext
    intro a
    apply evaluateFibre_injective f hf s
    funext e'
    obtain ⟨e, he⟩ := (transport_bijective hf (repres u).toPath).surjective e'
    have he' : transport hf (repres v).toPath e = e' := (congrFun huv e).symm.trans he
    have hA := evaluateFibre_transport f hf H (repres u).toPath a e
    have hB := evaluateFibre_transport f hf H (repres v).toPath a e
    rw [he] at hA
    rw [he'] at hB
    exact hA.trans hB.symm
  let _ : Finite (Set.range ρ) := Finite.of_injective encode hi
  exact Set.toFinite _

#print axioms evaluatePair_isLocallyConstant
#print axioms evaluateFibre_injective
#print axioms finiteCoverMonodromy

end

end MumfordUpstream.FiniteCoverGermEvaluation
