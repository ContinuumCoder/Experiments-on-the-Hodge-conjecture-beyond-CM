import MumfordUpstream.CoveringLifts
import MumfordUpstream.RelativeSupportPullback
import OAI.AlgebraicTopology.Products.Cup
import OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Trace on the actual singular cochains of a finite covering -/

namespace MumfordUpstream.FiniteCoverCochainTrace

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.CoveringLifts
open MumfordUpstream.RelativeSupportPullback
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev cochains := Basic.singularCochains Q
private abbrev Δ (n : ℕ) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌

local instance simplexSimplyConnected (n : ℕ) : SimplyConnectedSpace (Δ n) := by
  change SimplyConnectedSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1))))
  let e : ULift (Convexity.StdSimplex ℝ (Fin (n + 1))) ≃ₜ _ := Homeomorph.ulift
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (by
    let : ContractibleSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) := inferInstance
    infer_instance)

local instance simplexLocallyPathConnected (n : ℕ) : LocallyPathConnectedSpace (Δ n) := by
  change LocallyPathConnectedSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1))))
  let S : Set (Fin (n + 1) → ℝ) := {f | (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1}
  have h : Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (t.weights : Fin (n + 1) → ℝ)) = S := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext f
    simp [S]
  have hs : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf.2, hg.2, mul_one, hab]
  let e : Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ S :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
      (Homeomorph.setCongr h)
  let : LocallyPathConnectedSpace S := hs.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    e.symm.locallyPathConnectedSpace
  exact (Homeomorph.ulift.symm :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ ULift _).locallyPathConnectedSpace

structure FiniteCover {E X : TopCat.{0}} (p : E ⟶ X) where
  covering : IsCoveringMap p
  finiteFiber : ∀ x : X, Finite {e : E // p e = x}

variable {E X : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)

private abbrev simplex (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

/-- The finite set of singular lifts is identified with the finite fibre
over any point of the simplex. -/
abbrev liftFintype {n : ℕ} (s : simplex X n) : Fintype (Lift p s.down) := by
  let a : Δ n := Classical.choice (inferInstance : Nonempty (Δ n))
  let u : Δ n ⟶ X := s.down
  let e := liftEvalEquiv p P.covering u a
  let : Finite {x : E // p x = u a} := P.finiteFiber _
  let : Fintype {x : E // p x = u a} := Fintype.ofFinite _
  exact Fintype.ofEquiv _ e.symm

private abbrev eval {Z : TopCat.{0}} {n : ℕ} (s : simplex Z n) :=
  Coefficients.simplicialEvaluation (TopCat.toSSet.obj Z) Q s

/-- The trace evaluates a cochain on all genuine lifts of a singular
simplex, each with coefficient one. -/
def traceDegree (n : ℕ) : (cochains E).X n ⟶ (cochains X).X n :=
  (ModuleCat.ofHom {
      toFun := fun a s =>
        letI := liftFintype P s
        ∑ t : Lift p s.down, eval (ULift.up t.val : simplex E n) a
      map_add' := by intro a b; funext s; simp only [map_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := by
        intro r a
        funext s
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, map_smul] }) ≫
    (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj X) Q n).inv

theorem traceDegree_eval {n : ℕ} (s : simplex X n) (a : (cochains E).X n) :
    eval s (traceDegree P n a) =
      letI := liftFintype P s
      ∑ t : Lift p s.down, eval (ULift.up t.val : simplex E n) a := by
  have H := ConcreteCategory.congr_hom
    (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj X) Q n).inv_hom_id
    (letI := liftFintype P s
     fun u : simplex X n => letI := liftFintype P u
       ∑ t : Lift p u.down, eval (ULift.up t.val : simplex E n) a)
  rw [← Coefficients.degreewiseFunctionIso_hom_apply]
  exact congrFun H s

private theorem faceSum {n : ℕ} (s : simplex X (n + 1)) (i : Fin (n + 2))
    (a : (cochains E).X n) :
    (letI := liftFintype P ((TopCat.toSSet.obj X).δ i s)
     ∑ t : Lift p ((TopCat.toSSet.obj X).δ i s).down, eval (ULift.up t.val : simplex E n) a) =
    (letI := liftFintype P s
     ∑ t : Lift p s.down, eval ((TopCat.toSSet.obj E).δ i (ULift.up t.val)) a) := by
  let u : Δ n ⟶ Δ (n + 1) := SimplexCategory.toTop.map (SimplexCategory.δ i)
  let b : Δ n := Classical.choice (inferInstance : Nonempty (Δ n))
  let s₀ : Δ (n + 1) ⟶ X := s.down
  let r : Lift p s.down → Lift p ((TopCat.toSSet.obj X).δ i s).down := restrictLift p s₀ u
  have hr : Function.Bijective r := bijective_restrictLift p P.covering s₀ u b
  let e := Equiv.ofBijective r hr
  let := liftFintype P s
  let := liftFintype P ((TopCat.toSSet.obj X).δ i s)
  exact (Fintype.sum_equiv e (fun t => eval ((TopCat.toSSet.obj E).δ i (ULift.up t.val)) a)
    (fun t => eval (ULift.up t.val : simplex E n) a) (fun _ => rfl)).symm

/-- The trace is a genuine cochain map. The finite sums over lifts of each
face and over faces of each lift agree by the unique lifting property. -/
theorem traceDegree_d (n : ℕ) :
    traceDegree P n ≫ (cochains X).d n (n + 1) =
      (cochains E).d n (n + 1) ≫ traceDegree P (n + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj X) Q
  intro s
  change eval s ((cochains X).d n (n + 1) (traceDegree P n a)) =
    eval s (traceDegree P (n + 1) ((cochains E).d n (n + 1) a))
  rw [show eval s ((cochains X).d n (n + 1) (traceDegree P n a)) =
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • eval ((TopCat.toSSet.obj X).δ i s) (traceDegree P n a) from
    Formulas.evaluation_coboundary_apply _ _ _ _]
  rw [traceDegree_eval]
  let := liftFintype P s
  calc
    _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        ∑ t : Lift p s.down, eval ((TopCat.toSSet.obj E).δ i (ULift.up t.val)) a := by
      apply Finset.sum_congr rfl
      intro i _
      rw [traceDegree_eval, faceSum P s i a]
    _ = ∑ t : Lift p s.down, ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        eval ((TopCat.toSSet.obj E).δ i (ULift.up t.val)) a := by
      simp_rw [Finset.smul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      exact (Formulas.evaluation_coboundary_apply _ _ _ _).symm

/-- The trace is defined on the whole singular cochain complex. -/
def trace : cochains E ⟶ cochains X where
  f := traceDegree P
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst j
    exact traceDegree_d P i

open OAI.AlgebraicTopology.Products.Cup OAI.AlgebraicTopology.Products.SimplexFaceIdentities in
/-- The projection formula holds on the actual cochains. Restriction of
lifts to the front face is bijective, and the back face is pulled back
from the fixed simplex of the base. -/
theorem traceDegree_cup_pullback (r s : ℕ) (a : (cochains E).X r) (b : (cochains X).X s) :
    traceDegree P (r + s) (singularCup E a ((Functor.singularPullback Q p).f s b)) =
      singularCup X (traceDegree P r a) b := by
  apply cochain_ext (TopCat.toSSet.obj X) Q
  intro σ
  let τ := frontFace (TopCat.toSSet.obj X) r s σ
  let β := backFace (TopCat.toSSet.obj X) r s σ
  change eval σ (traceDegree P (r + s) (singularCup E a ((Functor.singularPullback Q p).f s b))) =
      eval σ (singularCup X (traceDegree P r a) b)
  rw [traceDegree_eval]
  have h : eval σ (singularCup X (traceDegree P r a) b) = eval τ (traceDegree P r a) * eval β b :=
    evaluation_cup _ _ _ _
  rw [h, traceDegree_eval]
  let := liftFintype P σ
  let := liftFintype P τ
  let u : Δ r ⟶ Δ (r + s) := SimplexCategory.toTop.map (frontInclusion r s)
  let x : Δ r := Classical.choice (inferInstance : Nonempty (Δ r))
  let σ₀ : Δ (r + s) ⟶ X := σ.down
  let ρ : Lift p σ₀ → Lift p τ.down := restrictLift p σ₀ u
  let e := Equiv.ofBijective ρ (bijective_restrictLift p P.covering σ₀ u x)
  have hβ (t : Lift p σ₀) :
      eval (backFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) ((Functor.singularPullback Q p).f s b) =
      eval β b := by
    let z : simplex E (r + s) := ULift.up t.val
    have hm : (TopCat.toSSet.map p).app _ z = σ := by
      apply ULift.ext
      exact t.property
    have hface : (TopCat.toSSet.map p).app _ (backFace (TopCat.toSSet.obj E) r s z) = β :=
      (backFace_naturality (TopCat.toSSet.map p) r s z).trans
        (congrArg (backFace (TopCat.toSSet.obj X) r s) hm)
    have hd := Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map p) b
      (backFace (TopCat.toSSet.obj E) r s z)
    exact hd.trans (congrArg (fun v => eval v b) hface)
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv e
  intro t
  have h' : eval (ULift.up t.val : simplex E (r + s))
      (singularCup E a ((Functor.singularPullback Q p).f s b)) =
      eval (frontFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) a *
        eval (backFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) ((Functor.singularPullback Q p).f s b) :=
    evaluation_cup _ _ _ _
  rw [h', hβ]
  rfl

open OAI.AlgebraicTopology.Products.Cup OAI.AlgebraicTopology.Products.SimplexFaceIdentities in
/-- The cochain projection formula with a pulled-back front factor. -/
theorem traceDegree_pullback_cup (r s : ℕ) (a : (cochains X).X r) (b : (cochains E).X s) :
    traceDegree P (r + s) (singularCup E ((Functor.singularPullback Q p).f r a) b) =
      singularCup X a (traceDegree P s b) := by
  apply cochain_ext (TopCat.toSSet.obj X) Q
  intro σ
  let τ := frontFace (TopCat.toSSet.obj X) r s σ
  let β := backFace (TopCat.toSSet.obj X) r s σ
  change eval σ (traceDegree P (r + s) (singularCup E ((Functor.singularPullback Q p).f r a) b)) =
      eval σ (singularCup X a (traceDegree P s b))
  rw [traceDegree_eval]
  have h : eval σ (singularCup X a (traceDegree P s b)) = eval τ a * eval β (traceDegree P s b) :=
    evaluation_cup _ _ _ _
  rw [h, traceDegree_eval]
  let := liftFintype P σ
  let := liftFintype P β
  let u : Δ s ⟶ Δ (r + s) := SimplexCategory.toTop.map (backInclusion r s)
  let x : Δ s := Classical.choice (inferInstance : Nonempty (Δ s))
  let σ₀ : Δ (r + s) ⟶ X := σ.down
  let ρ : Lift p σ₀ → Lift p β.down := restrictLift p σ₀ u
  let e := Equiv.ofBijective ρ (bijective_restrictLift p P.covering σ₀ u x)
  have hτ (t : Lift p σ₀) :
      eval (frontFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) ((Functor.singularPullback Q p).f r a) =
      eval τ a := by
    let z : simplex E (r + s) := ULift.up t.val
    have hm : (TopCat.toSSet.map p).app _ z = σ := by
      apply ULift.ext
      exact t.property
    have hface : (TopCat.toSSet.map p).app _ (frontFace (TopCat.toSSet.obj E) r s z) = τ :=
      (frontFace_naturality (TopCat.toSSet.map p) r s z).trans
        (congrArg (frontFace (TopCat.toSSet.obj X) r s) hm)
    have hd := Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map p) a
      (frontFace (TopCat.toSSet.obj E) r s z)
    exact hd.trans (congrArg (fun v => eval v a) hface)
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro t
  have h' : eval (ULift.up t.val : simplex E (r + s))
      (singularCup E ((Functor.singularPullback Q p).f r a) b) =
      eval (frontFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) ((Functor.singularPullback Q p).f r a) *
        eval (backFace (TopCat.toSSet.obj E) r s (ULift.up t.val)) b := evaluation_cup _ _ _ _
  rw [h', hτ]
  rfl

private abbrev preimage (V : Opens X) := (Opens.map p).obj V

include P in
/-- Restriction to the actual inverse image of an open preserves the
covering map and its finite fibres. -/
theorem restrictCover (V : Opens X) : FiniteCover (inverseImageOpenMap p V) where
  covering := P.covering.restrictPreimage (V : Set X)
  finiteFiber x := by
    let : Finite {e : E // p e = x.val} := P.finiteFiber _
    let F : {e : preimage (p := p) V // inverseImageOpenMap p V e = x} →
        {e : E // p e = x.val} := fun e => ⟨e.val.val, congrArg Subtype.val e.property⟩
    exact Finite.of_injective F (fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun e : {e : E // p e = x.val} => e.val) h)))

private def liftOpenEquiv {A : TopCat.{0}} (V : Opens X) (s : A ⟶ TopCat.of V) :
    Lift (inverseImageOpenMap p V) s ≃ Lift p (s ≫ V.inclusion') where
  toFun t := ⟨t.val ≫ (preimage (p := p) V).inclusion', by
    apply TopCat.ext
    intro a
    exact congrArg Subtype.val (congrArg (fun z : A ⟶ TopCat.of V => z a) t.property)⟩
  invFun t :=
    let h (a : A) : p (t.val a) = (s a).val := congrArg (fun z : A ⟶ X => z a) t.property
    ⟨TopCat.ofHom ⟨fun a => ⟨t.val a, show p (t.val a) ∈ V from (h a).symm ▸ (s a).property⟩,
      t.val.hom.continuous.subtype_mk _⟩, by
      apply TopCat.ext
      intro a
      exact Subtype.ext (h a)⟩
  left_inv t := by
    apply Subtype.ext
    apply TopCat.ext
    intro a
    exact Subtype.ext rfl
  right_inv t := by
    apply Subtype.ext
    apply TopCat.ext
    intro a
    rfl

/-- Restricting the covering trace to any open gives the trace of the
actual restricted covering, already on the singular cochain complexes. -/
theorem trace_restrict (V : Opens X) :
    trace P ≫ Functor.singularPullback Q V.inclusion' =
      Functor.singularPullback Q (preimage (p := p) V).inclusion' ≫ trace (restrictCover P V) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj (TopCat.of V)) Q
  intro s
  let W := preimage (p := p) V
  let s' : simplex X n := ULift.up (s.down ≫ V.inclusion')
  change eval s ((Functor.singularPullback Q V.inclusion').f n (traceDegree P n a)) =
    eval s (traceDegree (restrictCover P V) n ((Functor.singularPullback Q W.inclusion').f n a))
  have hE := Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map V.inclusion') (traceDegree P n a) s
  change eval s ((Functor.singularPullback Q V.inclusion').f n (traceDegree P n a)) =
    eval s' (traceDegree P n a) at hE
  rw [hE, traceDegree_eval, traceDegree_eval]
  let := liftFintype P s'
  let := liftFintype (restrictCover P V) s
  let e := liftOpenEquiv (p := p) V s.down
  apply (Fintype.sum_equiv e
    (fun t => eval (ULift.up t.val : simplex (TopCat.of W) n) ((Functor.singularPullback Q W.inclusion').f n a))
    (fun t => eval (ULift.up t.val : simplex E n) a) ?_).symm
  intro t
  exact Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map W.inclusion') a (ULift.up t.val)

/-- The traces over all base opens are compatible with every restriction.
Surjectivity of cochain restriction from the total space allows the square
to be checked on the already normalized traces from that total space. -/
theorem trace_restrict_map {U V : Opens X} (r : U ⟶ V) :
    trace (restrictCover P V) ≫ Functor.singularPullback Q ((Opens.toTopCat X).map r) =
      Functor.singularPullback Q ((Opens.toTopCat E).map ((Opens.map p).map r)) ≫
        trace (restrictCover P U) := by
  let I := Functor.singularPullback Q (preimage (p := p) V).inclusion'
  let J := Functor.singularPullback Q (preimage (p := p) U).inclusion'
  let a := Functor.singularPullback Q ((Opens.toTopCat E).map ((Opens.map p).map r))
  let d := Functor.singularPullback Q ((Opens.toTopCat X).map r)
  let b := Functor.singularPullback Q V.inclusion'
  let c := Functor.singularPullback Q U.inclusion'
  let : Mono (preimage (p := p) V).inclusion' := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  let : Epi I := inferInstanceAs (Epi (Functor.singularPullback Q (preimage (p := p) V).inclusion'))
  have hE : I ≫ a = J := by
    rw [show I ≫ a = _ from
      (Functor.singularPullback_comp Q ((Opens.toTopCat E).map ((Opens.map p).map r))
        (preimage (p := p) V).inclusion').symm]
    rfl
  have hX : b ≫ d = c := by
    rw [show b ≫ d = _ from
      (Functor.singularPullback_comp Q ((Opens.toTopCat X).map r) V.inclusion').symm]
    rfl
  apply (cancel_epi I).mp
  change I ≫ trace (restrictCover P V) ≫ d = I ≫ a ≫ trace (restrictCover P U)
  rw [← Category.assoc I, ← trace_restrict P V, Category.assoc, hX,
    trace_restrict P U, ← Category.assoc I, hE]

/-- On a single clopen sheet, the covering trace is the pullback along its
section. Every other lift of a connected simplex misses the sheet and
contributes zero for a cochain supported there. -/
theorem traceDegree_eq_section_of_supported (j : X ⟶ E) (hj : j ≫ p = 𝟙 X)
    (hcl : IsClopen (Set.range j)) (n : ℕ) (a : (cochains E).X n)
    (ha : (Functor.singularPullback Q
      (show TopCat.of ((Set.range j)ᶜ : Set E) ⟶ E from TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).f n a = 0) :
    traceDegree P n a = (Functor.singularPullback Q j).f n a := by
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj X) Q
  intro σ
  let s : Δ n ⟶ X := σ.down
  let t₀ : Lift p s := ⟨s ≫ j, by rw [Category.assoc, hj, Category.comp_id]⟩
  let e : TopCat.of ((Set.range j)ᶜ : Set E) ⟶ E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let := liftFintype P σ
  classical
  have htrace := traceDegree_eval P σ a
  change eval σ (traceDegree P n a) = ∑ t : Lift p s, eval (ULift.up t.val : simplex E n) a at htrace
  rw [htrace]
  have hz (t : Lift p s) (ht : t ≠ t₀) : eval (ULift.up t.val : simplex E n) a = 0 := by
    let U : Set (Δ n) := t.val ⁻¹' Set.range j
    have hU : IsClopen U := ⟨hcl.isClosed.preimage t.val.hom.continuous,
      hcl.isOpen.preimage t.val.hom.continuous⟩
    have hempty : U = ∅ := by
      by_contra hne
      have hn : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hfull : U = Set.univ := hU.eq_univ hn
      apply ht
      apply Subtype.ext
      apply TopCat.ext
      intro v
      obtain ⟨x, hx⟩ : t.val v ∈ Set.range j := by
        change v ∈ U
        rw [hfull]
        trivial
      have hx' : p (j x) = x := congrArg (fun F : X ⟶ X => F x) hj
      have hv : p (t.val v) = s v := congrArg (fun F : Δ n ⟶ X => F v) t.property
      change t.val v = j (s v)
      exact hx.symm.trans (congrArg (fun y : X => j y)
        (hx'.symm.trans ((congrArg (fun y : E => p y) hx).trans hv)))
    have hmiss (v : Δ n) : t.val v ∈ ((Set.range j)ᶜ : Set E) := by
      change v ∉ U
      rw [hempty]
      exact Set.notMem_empty v
    let t' : Δ n ⟶ TopCat.of ((Set.range j)ᶜ : Set E) := TopCat.ofHom
      ⟨fun v => ⟨t.val v, hmiss v⟩, t.val.hom.continuous.subtype_mk hmiss⟩
    have H := Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map e) a
      (ULift.up t' : simplex (TopCat.of ((Set.range j)ᶜ : Set E)) n)
    change eval (ULift.up t' : simplex (TopCat.of ((Set.range j)ᶜ : Set E)) n)
      ((Functor.singularPullback Q e).f n a) = eval (ULift.up t.val : simplex E n) a at H
    have hz' : (Functor.singularPullback Q e).f n a = 0 := ha
    rw [hz', map_zero] at H
    exact H.symm
  rw [Fintype.sum_eq_single t₀ hz]
  exact (Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map j) a σ).symm

#print axioms traceDegree_d
#print axioms trace
#print axioms traceDegree_cup_pullback
#print axioms traceDegree_pullback_cup
#print axioms trace_restrict
#print axioms trace_restrict_map
#print axioms traceDegree_eq_section_of_supported

end

end MumfordUpstream.FiniteCoverCochainTrace
