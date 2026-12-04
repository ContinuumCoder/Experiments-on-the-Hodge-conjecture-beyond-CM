import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mumford.CurveSheafLifting
import Mumford.DerivedSingleUnit

/-! # Acyclicity at the finitely many omitted points of a compact curve -/

namespace Mumford.CurveFiniteSupportSheaf

open CategoryTheory Limits TopologicalSpace TopCat
open Mumford.DeligneIntersectionComplex
open scoped AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Q := ModuleCat.{0} ℚ
private abbrev stalk {X : TopCat.{0}} (x : X) :=
  Sheaf.forget Q X ⋙ Presheaf.stalkFunctor Q x

local instance : Limits.PreservesFilteredColimitsOfSize.{0, 0} (forget Q) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0} _

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Q :=
  HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

private theorem vectorSpace_injective (M : Q) : Injective M := by
  constructor
  intro A B g f h
  have hf := (ModuleCat.mono_iff_injective f).mp h
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun hr x
  change g.hom (r (f.hom x)) = g.hom x
  exact congrArg g.hom hx

variable {X : TopCat.{0}} [T1Space X]
variable (F : RationalSheaves X) (T : Set X)

local instance (x : X) (U : Opens X) : Decidable (x ∈ U) := Classical.propDecidable _

private def pointSheaf (F : RationalSheaves X) (T : Set X) (p : T) : RationalSheaves X :=
  skyscraperSheaf (p : X) ((stalk p.val).obj F)

private def pointMap (p : T) : F ⟶ pointSheaf F T p :=
  (stalkSkyscraperSheafAdjunction (C := Q) p.val).unit.app F

omit [T1Space X] in
private theorem pointMap_own_stalk_isIso (p : T) : IsIso ((stalk p.val).map (pointMap F T p)) := by
  let A := (stalk p.val).obj F
  let adj := stalkSkyscraperSheafAdjunction (C := Q) p.val
  let c := adj.counit.app A
  have hc : IsIso c := by
    change IsIso ((skyscraperPresheafStalkOfSpecializes p.val A specializes_rfl).hom)
    infer_instance
  have h : (stalk p.val).map (pointMap F T p) ≫ c = 𝟙 _ := adj.left_triangle_components F
  have he : (stalk p.val).map (pointMap F T p) = inv c := by
    apply (cancel_mono c).mp
    simpa using h
  rw [he]
  infer_instance

private theorem pointSheaf_stalk_isZero (x : X) (p : T) (hn : (p : X) ≠ x) :
    IsZero ((stalk x).obj (pointSheaf F T p)) := by
  have h : ¬ p.val ⤳ x := fun hp => hn hp.eq
  exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal p.val ((stalk p.val).obj F) h).isZero

private def pointFan_isLimit (hF : ∀ x ∉ T, IsZero ((stalk x).obj F)) (x : X) :
    IsLimit (Fan.mk ((stalk x).obj F) (fun p : T => (stalk x).map (pointMap F T p))) := by
  by_cases hx : x ∈ T
  · let p : T := ⟨x, hx⟩
    let a := (stalk x).map (pointMap F T p)
    have hA : IsIso a := pointMap_own_stalk_isIso F T p
    refine Fan.IsLimit.mk _ (fun s => s.proj p ≫ inv a) ?_ ?_
    · intro s q
      by_cases hp : q = p
      · subst q
        change (s.proj p ≫ inv a) ≫ a = s.proj p
        simp
      · exact (pointSheaf_stalk_isZero F T x q (fun e => hp (Subtype.ext e))).eq_of_tgt _ _
    · intro s m hm
      apply (cancel_mono a).mp
      have hp := hm p
      change m ≫ a = s.proj p at hp
      simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hp
  · refine Fan.IsLimit.mk _ (fun _ => 0) ?_ ?_
    · intro s p
      exact (pointSheaf_stalk_isZero F T x p (fun e => hx (e ▸ p.property))).eq_of_tgt _ _
    · intro s m hm
      exact (hF x hx).eq_of_tgt _ _

/-- A rational sheaf supported at a finite set of closed points is the
product of its skyscraper sheaves. The isomorphism uses the actual stalks. -/
theorem finiteSupport_pointMap_isIso (hT : T.Finite)
    (hF : ∀ x ∉ T, IsZero ((stalk x).obj F)) :
    IsIso (Pi.lift (pointMap F T)) := by
  classical
  let := hT.fintype
  let m := Pi.lift (pointMap F T)
  let hSt (x : X) : IsIso ((Presheaf.stalkFunctor Q x).map m.hom) := by
    let S := stalk x
    let P := pointSheaf F T
    let e := PreservesProduct.iso S P
    let l := pointFan_isLimit F T hF x
    let k := productIsProduct (fun p : T => S.obj (P p))
    have h : S.map m ≫ e.hom = (l.conePointUniqueUpToIso k).hom := by
      apply Pi.hom_ext
      intro p
      have hm : m ≫ Pi.π P p = pointMap F T p := limit.lift_π (Fan.mk F (pointMap F T)) (Discrete.mk p)
      rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, ← S.map_comp, hm]
      exact (k.fac (Fan.mk (S.obj F) (fun q : T => S.map (pointMap F T q))) (Discrete.mk p)).symm
    change IsIso (S.map m)
    rw [← Category.comp_id (S.map m), ← e.hom_inv_id, ← Category.assoc, h]
    infer_instance
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso m

/-- Positive-degree cohomology of a rational sheaf supported at finitely
many closed points vanishes because the sheaf is injective. -/
theorem finiteSupport_injective (hT : T.Finite)
    (hF : ∀ x ∉ T, IsZero ((stalk x).obj F)) : Injective F := by
  classical
  let m := Pi.lift (pointMap F T)
  have hIso : IsIso m := finiteSupport_pointMap_isIso F T hT hF
  apply Injective.of_iso (asIso m).symm
  constructor
  intro A B g f hf
  let P := pointSheaf F T
  have hP (p : T) : Injective (P p) := by
    let J := (stalk p.val).obj F
    have hJ : Injective J := vectorSpace_injective J
    exact Injective.injective_of_adjoint (stalkSkyscraperSheafAdjunction (C := Q) p.val) J
  choose u hu using fun p => (hP p).factors (g ≫ Pi.π P p) f
  refine ⟨Pi.lift u, ?_⟩
  apply Pi.hom_ext
  intro p
  change (f ≫ Pi.lift u) ≫ Pi.π P p = g ≫ Pi.π P p
  have hπ : Pi.lift u ≫ Pi.π P p = u p := limit.lift_π (Fan.mk B u) (Discrete.mk p)
  rw [Category.assoc, hπ]
  exact hu p

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite set of points contributes no positive-degree sheaf cohomology. -/
theorem finiteSupport_cohomology_isZero (hT : T.Finite)
    (hF : ∀ x ∉ T, IsZero ((stalk x).obj F)) (n : ℤ) (hn : 0 < n) :
    IsZero (rationalSheafCohomology X n F) := by
  let Γ := rationalGlobalSections X
  let : Γ.IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology X) Q).isRightAdjoint
  let : Γ.Additive := Functor.additive_of_preserves_binary_products _
  let K : CochainComplex.Plus (RationalSheaves X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj F, ⟨0, inferInstance⟩⟩
  let L : CochainComplex.Plus Q :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (Γ.obj F), ⟨0, inferInstance⟩⟩
  let hI (j : ℤ) : Injective (K.obj.X j) := by
    by_cases hj : j = 0
    · subst j
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).symm
        (finiteSupport_injective F T hT hF)
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 F j hj).injective
  let e := Mumford.DerivedSingleUnit.mapSingleIso Γ F 0
  let u := Γ.rightDerivedFunctorPlusUnit.app K
  let hu : IsIso u := isIso_rightDerivedUnit_of_injective Γ K
  let Qd := DerivedCategory.Plus.Q (C := Q)
  let H := DerivedCategory.Plus.homologyFunctor Q n
  let a : Qd.obj L ≅ Γ.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) :=
    (Qd.mapIso e).symm ≪≫ asIso u
  let : (Qd.obj L).IsLE 0 := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
    change (DerivedCategory.Q.obj L.obj).IsLE 0
    dsimp [L]
    infer_instance
  have hz : IsZero (H.obj (Qd.obj L)) := DerivedCategory.Plus.isZero_homology_of_isLE _ 0 n hn
  exact hz.of_iso (H.mapIso a).symm

/-- The kernel and cokernel of a morphism invertible off a finite set have
no positive-degree cohomology. -/
theorem kernel_cokernel_cohomology_isZero {G : RationalSheaves X} (u : F ⟶ G)
    (hT : T.Finite) (hU : ∀ x ∉ T, IsIso ((stalk x).map u))
    (n m : ℤ) (hn : 0 < n) (hm : 0 < m) :
    IsZero (rationalSheafCohomology X n (kernel u)) ∧
      IsZero (rationalSheafCohomology X m (cokernel u)) := by
  constructor
  · apply finiteSupport_cohomology_isZero (kernel u) T hT _ n hn
    intro x hx
    let : IsIso ((stalk x).map u) := hU x hx
    exact (isZero_kernel_of_mono ((stalk x).map u)).of_iso (PreservesKernel.iso (stalk x) u)
  · apply finiteSupport_cohomology_isZero (cokernel u) T hT _ m hm
    intro x hx
    let : IsIso ((stalk x).map u) := hU x hx
    exact (isZero_cokernel_of_epi ((stalk x).map u)).of_iso (PreservesCokernel.iso (stalk x) u)

#print axioms finiteSupport_injective
#print axioms finiteSupport_cohomology_isZero
#print axioms kernel_cokernel_cohomology_isZero

end

end Mumford.CurveFiniteSupportSheaf
