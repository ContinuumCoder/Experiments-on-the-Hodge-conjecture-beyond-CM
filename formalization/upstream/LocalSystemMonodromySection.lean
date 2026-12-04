import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mumford.MonodromySpan
import Mumford.LocalSystemKernel
import MumfordUpstream.CurveCoverEquivariantCoefficients
import MumfordUpstream.CurveFiniteSurfaceCoverSum
import MumfordUpstream.FiniteCoverLocalSystem

/-! Split a morphism from finite covering coefficients by using the
monodromy of its actual stalk map. -/

namespace MumfordUpstream

open CategoryTheory Limits TopologicalSpace
open Mumford Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveCoverEquivariantCoefficients
open Mumford.LocalSystemKernel
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.FiniteCoverLocalSystem
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.{0} ℚ
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s
local instance monodromyStalkAdditive {S : TopCat.{0}} (s : S) : (ST s).Additive := by
  unfold ST rationalStalkFunctor
  infer_instance
local instance monodromyFiniteBiproducts (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The fully faithful monodromy functor for rational local systems on
a connected, locally simply connected space. The fibre functor in this
statement is the ordinary sheaf stalk. -/
structure StalkMonodromyFullFaithful (S : TopCat.{0}) (s : S) where
  representation (F : RationalSheaves S) : HasLocalGermBasis F →
    FundamentalGroup S s →* ((ST s).obj F ≃ₗ[ℚ] (ST s).obj F)
  intertwines {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L) (f : F ⟶ L) :
    ∀ g x, ((ST s).map f).hom (representation F hF g x) =
      representation L hL g (((ST s).map f).hom x)
  full {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L)
    (a : (ST s).obj F →ₗ[ℚ] (ST s).obj L)
    (ha : ∀ g x, a (representation F hF g x) = representation L hL g (a x)) :
    ∃ f : F ⟶ L, ((ST s).map f).hom = a
  faithful {F L : RationalSheaves S} (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L)
    (f g : F ⟶ L) : (ST s).map f = (ST s).map g → f = g

private theorem finite_monodromy_biproduct {S : TopCat.{0}} (s : S)
    (frame : StalkMonodromyFullFaithful S s) {I : Type} [Fintype I] (F : I → RationalSheaves S)
    (hF : ∀ i, HasLocalGermBasis (F i)) (hS : HasLocalGermBasis (⨁ F))
    (hFinite : ∀ i, (Set.range (frame.representation (F i) (hF i))).Finite) :
    (Set.range (frame.representation (⨁ F) hS)).Finite := by
  classical
  let ρ := frame.representation (⨁ F) hS
  let σ (i : I) := frame.representation (F i) (hF i)
  let plan (x : Set.range ρ) := Classical.choose x.property
  have hPlan (x : Set.range ρ) : ρ (plan x) = x.val := Classical.choose_spec x.property
  letI (i : I) : Finite (Set.range (σ i)) := hFinite i
  let encode (x : Set.range ρ) (i : I) : Set.range (σ i) := ⟨σ i (plan x),Set.mem_range_self _⟩
  have hInject : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    rw [← hPlan x,← hPlan y]
    apply LinearEquiv.ext
    intro z
    let π (i : I) := (ST s).map (biproduct.π F i)
    let ι (i : I) := (ST s).map (biproduct.ι F i)
    have hπ (i : I) : π i (ρ (plan x) z) = π i (ρ (plan y) z) := by
      have hσ := congrArg (fun w : ∀ i, Set.range (σ i) => (w i).val) hxy
      change σ i (plan x) = σ i (plan y) at hσ
      exact (frame.intertwines hS (hF i) (biproduct.π F i) (plan x) z).trans
        ((congrArg (fun A => A (π i z)) hσ).trans
          (frame.intertwines hS (hF i) (biproduct.π F i) (plan y) z).symm)
    have hTotal : ∑ i, π i ≫ ι i = 𝟙 _ := by
      simp only [π,ι,← Functor.map_comp,← Functor.map_sum,biproduct.total,(ST s).map_id]
    have hEval (z : (ST s).obj (⨁ F)) : ∑ i, ι i (π i z) = z := by
      have h := ConcreteCategory.congr_hom hTotal z
      simpa only [ModuleCat.hom_sum,LinearMap.sum_apply,ConcreteCategory.comp_apply,ConcreteCategory.id_apply] using h
    rw [← hEval (ρ (plan x) z),← hEval (ρ (plan y) z)]
    exact Finset.sum_congr rfl fun i _ => congrArg (ι i) (hπ i)
  let : Finite (Set.range ρ) := Finite.of_injective encode hInject
  exact Set.toFinite (Set.range ρ)

/-- The covering-space monodromy theorem, in its rational permutation
representation formulation for the constant sheaf on a finite cover. -/
def FiniteCoverMonodromy {S : TopCat.{0}} (s : S) (frame : StalkMonodromyFullFaithful S s) : Prop :=
  ∀ {U : TopCat.{0}} (f : U ⟶ S), IsCoveringMap f → (∀ x : S, (f ⁻¹' ({x} : Set S)).Finite) →
    ∀ h : HasLocalGermBasis ((rationalSheafPushforward f).obj (constantRationalSheaf U)),
      (Set.range (frame.representation _ h)).Finite

private theorem equivariantSection_of_finiteMonodromy {H : Type} [Group H] {V W : Q}
    (ρ : H →* V ≃ₗ[ℚ] V) (σ : H →* W ≃ₗ[ℚ] W)
    (hρ : (Set.range ρ).Finite) (hσ : (Set.range σ).Finite)
    (a : V →ₗ[ℚ] W) (ha : ∀ h x, a (ρ h x) = σ h (a x)) (hsur : Function.Surjective a) :
    ∃ b : W →ₗ[ℚ] V, (∀ h x, b (σ h x) = ρ h (b x)) ∧ ∀ x, a (b x) = x := by
  classical
  let T := (V ≃ₗ[ℚ] V) × (W ≃ₗ[ℚ] W)
  let r : H →* T := ρ.prod σ
  let K := r.range
  have hK : (Set.range r).Finite := (hρ.prod hσ).subset (by rintro _ ⟨h,rfl⟩; exact ⟨⟨h,rfl⟩,⟨h,rfl⟩⟩)
  letI : Fintype K := hK.fintype
  let ρ₀ := (MonoidHom.fst _ _).comp K.subtype
  let σ₀ := (MonoidHom.snd _ _).comp K.subtype
  have he (g : K) (x : V) : a (ρ₀ g x) = σ₀ g (a x) := by
    obtain ⟨h,hh⟩ := g.property
    change a (g.val.1 x) = g.val.2 (a x)
    rw [← hh]
    exact ha h x
  obtain ⟨b,hb,hr⟩ := exists_equivariantCoefficientSection ρ₀ σ₀ a he hsur
  exact ⟨b,fun h x => hb ⟨r h,⟨h,rfl⟩⟩ x,hr⟩

private abbrev K (S : TopCat.{0}) (s : S) := FundamentalGroup S s

/-- Parallel transport in a local system takes values in its actual
stalks. The identities specify a functor on the fundamental groupoid. -/
structure LocalSystemPathTransport {S : TopCat.{0}} (L : RationalSheaves S) where
  along {s t : S} : Path.Homotopic.Quotient s t → ((ST s).obj L ≃ₗ[ℚ] (ST t).obj L)
  along_refl (s : S) (x : (ST s).obj L) : along (Path.Homotopic.Quotient.refl s) x = x
  along_trans {s t u : S} (a : Path.Homotopic.Quotient s t) (b : Path.Homotopic.Quotient t u)
    (x : (ST s).obj L) : along (a.trans b) x = along b (along a x)

/-- Transport along two paths with the same endpoints differs by the
monodromy of a loop in the common target stalk. -/
theorem transportedStalk_differs_by_monodromy {S : TopCat.{0}} {L : RationalSheaves S}
    (T : LocalSystemPathTransport L) {s t : S}
    (a b : Path.Homotopic.Quotient s t) (x : (ST s).obj L)
    (σ : K S t →* ((ST t).obj L ≃ₗ[ℚ] (ST t).obj L))
    (hσ : ∀ g : K S t, σ g = T.along g.toPath) :
    ∃ g : K S t, σ g (T.along a x) = T.along b x := by
  let g : K S t := FundamentalGroup.fromPath (a.symm.trans b)
  have hInv : T.along a.symm (T.along a x) = x := by
    rw [← T.along_trans,Path.Homotopic.Quotient.trans_symm,T.along_refl]
  refine ⟨g,?_⟩
  rw [hσ]
  change T.along (a.symm.trans b) (T.along a x) = T.along b x
  rw [T.along_trans,hInv]

/-- A classifying fibre can lie in the larger open. The classes found
on the smaller-open cover can each be transported along its own path
in the larger open. This produces one spanning family in a common
smaller-open stalk, with the required monodromy membership. -/
theorem exists_spanning_stalk_of_parallel_transports {S : TopCat.{0}} {L : RationalSheaves S}
    (T : LocalSystemPathTransport L) {s t : S} {V W : Q}
    (e : (ST t).obj L ≃ₗ[ℚ] W)
    (a : V →ₗ[ℚ] W)
    (σ : K S t →* W ≃ₗ[ℚ] W)
    (hσ : ∀ g : K S t, ∀ x, σ g (e x) = e (T.along g.toPath x))
    {I : Type} (v : I → (ST s).obj L) (hSpan : Submodule.span ℚ (Set.range v) = ⊤)
    (q : Path.Homotopic.Quotient s t) (r : I → Path.Homotopic.Quotient s t)
    (hr : ∀ i, e (T.along (r i) (v i)) ∈ a.range) :
    ∃ (w : I → W), Submodule.span ℚ (Set.range w) = ⊤ ∧
      ∀ i, ∃ g : K S t, σ g (w i) ∈ a.range := by
  let b := (T.along q).trans e
  let w (i : I) := b (v i)
  refine ⟨w,?_,?_⟩
  · have h := congrArg (Submodule.map b.toLinearMap) hSpan
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr b.surjective] at h
    exact h
  · intro i
    let g : K S t := FundamentalGroup.fromPath (q.symm.trans (r i))
    have hInv : T.along q.symm (T.along q (v i)) = v i := by
      rw [← T.along_trans,Path.Homotopic.Quotient.trans_symm,T.along_refl]
    refine ⟨g,?_⟩
    change σ g (e (T.along q (v i))) ∈ a.range
    rw [hσ]
    change e (T.along (q.symm.trans (r i)) (T.along q (v i))) ∈ a.range
    rw [T.along_trans,hInv]
    exact hr i

/-- A spanning family can be transported in the larger open. If
removing finitely many points maps surjectively on fundamental groups,
the smaller-open coefficient morphism is split. -/
theorem exists_section_of_transported_spanning_stalk {S : TopCat.{0}} (s : S)
    (frame : StalkMonodromyFullFaithful S s) {F L : RationalSheaves S}
    (hF : HasLocalGermBasis F) (hL : HasLocalGermBasis L) (f : F ⟶ L)
    (hFinite : (Set.range (frame.representation F hF)).Finite)
    {G : Type} [Group G] (j : K S s →* G) (hj : Function.Surjective j)
    (σ : G →* ((ST s).obj L ≃ₗ[ℚ] (ST s).obj L))
    (hRestrict : frame.representation L hL = σ.comp j)
    {I : Type} (v : I → (ST s).obj L) (hSpan : Submodule.span ℚ (Set.range v) = ⊤)
    (hTransport : ∀ i, ∃ g : G, σ g (v i) ∈ ((ST s).map f).hom.range) :
    ∃ e : L ⟶ F, e ≫ f = 𝟙 _ := by
  let a := ((ST s).map f).hom
  let ρ := frame.representation F hF
  have hρσ (h : K S s) (x : (ST s).obj F) : a (ρ h x) = σ (j h) (a x) := by
    have h := frame.intertwines hF hL f h x
    rw [hRestrict] at h
    exact h
  have hA := monodromyCoefficient_surjective j hj ρ σ a hρσ v hSpan hTransport
  have hσ := finite_monodromy_of_surjective_coefficient j hj ρ σ a hρσ hFinite hA
  have hσ' : (Set.range (frame.representation L hL)).Finite := by
    rw [hRestrict]
    apply hσ.subset
    rintro _ ⟨h,rfl⟩
    exact ⟨j h,rfl⟩
  obtain ⟨b,hb,hRight⟩ := equivariantSection_of_finiteMonodromy ρ (frame.representation L hL)
    hFinite hσ' a (frame.intertwines hF hL f) hA
  obtain ⟨e,he⟩ := frame.full hL hF b hb
  refine ⟨e,frame.faithful hL hL _ _ ?_⟩
  rw [(ST s).map_comp e f,(ST s).map_id L]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change a (((ST s).map e).hom x) = x
  rw [he,hRight]

#print axioms exists_section_of_transported_spanning_stalk
#print axioms transportedStalk_differs_by_monodromy
#print axioms exists_spanning_stalk_of_parallel_transports

/-- A spanning family of transported surface classes splits the actual
sum of finite covering coefficients. The resulting sections are the
ones used in the compact Leray correction. -/
theorem exists_joint_section_of_transported_cover_stalk {B : TopCat.{0}} {U : Opens B}
    [LocallyConnectedSpace ((Opens.toTopCat B).obj U)]
    (s : (Opens.toTopCat B).obj U) (frame : StalkMonodromyFullFaithful ((Opens.toTopCat B).obj U) s)
    (finiteMonodromy : FiniteCoverMonodromy (S := (Opens.toTopCat B).obj U) s frame)
    {I : Type} [Fintype I] (C : I → CompactSurfaceCover U)
    {L : RationalSheaves ((Opens.toTopCat B).obj U)} (hL : HasLocalGermBasis L)
    (b : ∀ i, (C i).coefficient ⟶ L)
    {G : Type} [Group G] (j : FundamentalGroup ((Opens.toTopCat B).obj U) s →* G) (hj : Function.Surjective j)
    (σ : G →* ((ST s).obj L ≃ₗ[ℚ] (ST s).obj L))
    (hRestrict : frame.representation L hL = σ.comp j)
    {J : Type} (v : J → (ST s).obj L) (hSpan : Submodule.span ℚ (Set.range v) = ⊤)
    (hTransport : ∀ i, ∃ g : G, σ g (v i) ∈ ((ST s).map (biproduct.desc b)).hom.range) :
    ∃ e : ∀ i, L ⟶ (C i).coefficient, ∑ i, e i ≫ b i = 𝟙 _ := by
  classical
  let F (i : I) := (C i).coefficient
  have hF (i : I) : HasLocalGermBasis (F i) :=
    pushforwardConstant_hasLocalGermBasis (C i).ν (C i).covering
  let hB := biproduct_hasLocalGermBasis F hF
  have hFinite (i : I) := finiteMonodromy (C i).ν (C i).covering (C i).finiteFibres (hF i)
  obtain ⟨e,he⟩ := exists_section_of_transported_spanning_stalk s frame hB hL (biproduct.desc b)
    (finite_monodromy_biproduct s frame F hF hB hFinite) j hj σ hRestrict v hSpan hTransport
  refine ⟨fun i => e ≫ biproduct.π F i,?_⟩
  simpa only [biproduct.desc_eq,Preadditive.comp_sum,Category.assoc] using he

#print axioms exists_joint_section_of_transported_cover_stalk

end
end MumfordUpstream
