import MumfordUpstream.GaussianWeierstrassTopologicalQuotient
import MumfordUpstream.GaussianOrderedRotations
import MumfordUpstream.CurveConstantExtension
import Mumford.CurveSheafLifting

/-! Rational trace on the whole branch-free Gaussian chart. The use of
the rotation and permutation labels includes the multiplicity of stabilizers. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open CategoryTheory Limits TopologicalSpace Opposite
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveSheafLifting
open Mumford.ConstantModuleAcyclic Mumford.CurveDerivedPushforward
open Mumford.CurveConstantExtension Mumford.DerivedOpenSupport
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5500
set_option maxRecDepth 2200

variable (p : IncidenceIndex → ℂ)

private abbrev Src := gaussianOrderedTop p
private abbrev Tgt := gaussianWeierstrassTop p
private abbrev q := gaussianWeierstrassTopMap p
private abbrev LC (X : TopCat.{0}) := coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) X
private abbrev M := (rationalSheafPushforward (q p)).obj (LC (Src p))
private abbrev L := LC (Tgt p)
private abbrev W (V : Opens (Tgt p)) := (Opens.map (q p)).obj V

def gaussianOrderedTopChart : Src p ≃ₜ MumfordUpstream.GaussianBoundaryParameter.OrderedOpen p :=
  (affineSchemePointHomeomorph (OrderedAffineRing p)).symm.trans (orderedCharacterHomeomorph p)

private abbrev charts := gaussianOrderedTopChart p

/-- The compensating elliptic rotations and permutations on the native
analytic Gaussian source. -/
def gaussianRotation (g : OrderedRotations) : C(Src p, Src p) :=
  ⟨fun x => (charts p).symm (rotatedPoint (charts p x) g.1 g.2),
    (charts p).symm.continuous.comp ((continuous_rotatedPoint g).comp (charts p).continuous)⟩

private theorem charts_apply (a : Src p) : charts p a = orderedTopPoint p a := rfl

theorem gaussianRotation_descends (g : OrderedRotations) (x : Src p) :
    q p (gaussianRotation p g x) = q p x := by
  symm
  apply (gaussianWeierstrassOpenMap_complexPoint_eq_iff p _ _).mpr
  change SameOrbit (charts p x) (charts p (gaussianRotation p g x))
  rw [show charts p (gaussianRotation p g x) = rotatedPoint (charts p x) g.1 g.2 from
    (charts p).apply_symm_apply _]
  exact rotatedPoint_sameOrbit _ _ _

theorem gaussianRotation_translate (g h : OrderedRotations) (x : Src p) :
    gaussianRotation p h (gaussianRotation p g x) =
      gaussianRotation p (translateRotation g h) x := by
  change (charts p).symm (rotatedPoint ((charts p) ((charts p).symm _)) h.1 h.2) =
    (charts p).symm (rotatedPoint (charts p x) (translateRotation g h).1 (translateRotation g h).2)
  rw [(charts p).apply_symm_apply, rotatedPoint_translate]

private theorem sameOrbit_gaussianRotation (a b : Src p)
    (h : SameOrbit (orderedTopPoint p a) (orderedTopPoint p b)) :
    ∃ g, gaussianRotation p g a = b := by
  rw [← charts_apply, ← charts_apply] at h
  obtain ⟨g, hg⟩ := (sameOrbit_iff_exists_rotation _ _).mp h
  exact ⟨g, (congrArg (charts p).symm hg).trans ((charts p).symm_apply_apply b)⟩

private def restrictedQ (V : Opens (Tgt p)) : C(W p V, V) :=
  ⟨fun x => ⟨q p x.val, x.property⟩,
    ((gaussianWeierstrassTopMap_proper p).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem restrictedQ_surjective (V : Opens (Tgt p)) : Function.Surjective (restrictedQ p V) := by
  intro y
  obtain ⟨x, hx⟩ := gaussianWeierstrassOpenMap_complexPoint_surjective p y.val
  have h : x ∈ W p V := by
    change schemeComplexPoints.map (gaussianWeierstrassOpenMap p) x ∈ V
    exact hx ▸ y.property
  exact ⟨⟨x, h⟩, Subtype.ext hx⟩

private def restrictedRotation (V : Opens (Tgt p)) (g : OrderedRotations) : C(W p V, W p V) := by
  have hm (x : W p V) : gaussianRotation p g x.val ∈ W p V := by
    change q p (gaussianRotation p g x.val) ∈ V
    rw [gaussianRotation_descends]
    exact x.property
  exact ⟨fun x => ⟨gaussianRotation p g x.val, hm x⟩,
    ((gaussianRotation p g).continuous.comp continuous_subtype_val).subtype_mk _⟩

private def orbitSum (V : Opens (Tgt p)) (a : LocallyConstant (W p V) ℚ) :
    LocallyConstant (W p V) ℚ :=
  ∑ g : OrderedRotations, a.comap (restrictedRotation p V g)

private theorem orbitSum_apply (V : Opens (Tgt p)) (a : LocallyConstant (W p V) ℚ) (x : W p V) :
    orbitSum p V a x = ∑ g : OrderedRotations, a (restrictedRotation p V g x) := by
  classical
  change LocallyConstant.evalₗ ℚ x (∑ g : OrderedRotations, a.comap (restrictedRotation p V g)) = _
  rw [map_sum]
  rfl

private theorem orbitSum_constantOnFibres (V : Opens (Tgt p)) (a : LocallyConstant (W p V) ℚ) :
    ∀ x y : W p V, SameOrbit (orderedTopPoint p x.val) (orderedTopPoint p y.val) →
      orbitSum p V a x = orbitSum p V a y := by
  intro x y h
  obtain ⟨g, hg⟩ := sameOrbit_gaussianRotation p x.val y.val h
  rw [orbitSum_apply, orbitSum_apply]
  symm
  apply Fintype.sum_bijective (translateRotation g) (translateRotation g).bijective
  intro k
  apply congrArg a
  apply Subtype.ext
  change gaussianRotation p k y.val = gaussianRotation p (translateRotation g k) x.val
  rw [← hg, gaussianRotation_translate]

private def traceSection (V : Opens (Tgt p)) (a : LocallyConstant (W p V) ℚ) :
    LocallyConstant V ℚ :=
  (existsUnique_gaussianLocalSectionDescent p V (orbitSum p V a)
    (orbitSum_constantOnFibres p V a)).exists.choose

private theorem traceSection_apply (V : Opens (Tgt p)) (a : LocallyConstant (W p V) ℚ) (x : W p V) :
    traceSection p V a (restrictedQ p V x) = ∑ g : OrderedRotations, a (restrictedRotation p V g x) :=
  ((existsUnique_gaussianLocalSectionDescent p V (orbitSum p V a)
    (orbitSum_constantOnFibres p V a)).exists.choose_spec x).trans (orbitSum_apply p V a x)

/-- The unit of locally constant rational functions for this finite map. -/
def gaussianSheafUnit : L p ⟶ M p where
  hom :=
    { app V := ModuleCat.ofHom
        { toFun := LocallyConstant.comap (restrictedQ p V.unop)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ _ _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl }

theorem gaussianSheafUnit_eq_lcRestriction : gaussianSheafUnit p = lcRestriction (q p) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LocallyConstant.ext
  intro x
  rfl

theorem gaussianSheafUnit_constant :
    constantSheafRestriction (q p) ≫
      (rationalSheafPushforward (q p)).map (constantModuleIso (Src p) (ModuleCat.of ℚ ℚ)).hom =
      (constantModuleIso (Tgt p) (ModuleCat.of ℚ ℚ)).hom ≫ gaussianSheafUnit p := by
  rw [gaussianSheafUnit_eq_lcRestriction]
  exact constantSheafRestriction_compare (q p)

/-- Summation over all rotation labels and their descended rational trace. -/
def gaussianSheafTrace : M p ⟶ L p where
  hom :=
    { app V := ModuleCat.ofHom
        { toFun := traceSection p V.unop
          map_add' a b := by
            apply LocallyConstant.ext
            intro y
            obtain ⟨x, rfl⟩ := restrictedQ_surjective p V.unop y
            change traceSection p V.unop (a + b) (restrictedQ p V.unop x) =
              traceSection p V.unop a (restrictedQ p V.unop x) +
                traceSection p V.unop b (restrictedQ p V.unop x)
            simp only [traceSection_apply, LocallyConstant.add_apply, Finset.sum_add_distrib]
          map_smul' r a := by
            apply LocallyConstant.ext
            intro y
            obtain ⟨x, rfl⟩ := restrictedQ_surjective p V.unop y
            change traceSection p V.unop (r • a) (restrictedQ p V.unop x) =
              r * traceSection p V.unop a (restrictedQ p V.unop x)
            simp only [traceSection_apply, LocallyConstant.smul_apply, smul_eq_mul, Finset.mul_sum] }
      naturality U V i := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro y
        obtain ⟨x, rfl⟩ := restrictedQ_surjective p V.unop y
        let x' : W p U.unop := ⟨x.val, ((Opens.map (q p)).map i.unop).le x.property⟩
        change traceSection p V.unop _ (restrictedQ p V.unop x) =
          traceSection p U.unop a (restrictedQ p U.unop x')
        rw [traceSection_apply, traceSection_apply]
        exact Finset.sum_congr rfl (fun _ _ => rfl) }

/-- Precomposition with an actual Gaussian rotation as a sheaf endomorphism
on the target of the finite map. -/
def gaussianRotationOnSheaf (g : OrderedRotations) : M p ⟶ M p where
  hom :=
    { app V := ModuleCat.ofHom
        { toFun := LocallyConstant.comap (restrictedRotation p V.unop g)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality _ _ _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl }

theorem gaussianRotationOnSheaf_apply (g : OrderedRotations) (V : Opens (Tgt p))
    (a : LocallyConstant (W p V) ℚ) (x : W p V) :
    (show LocallyConstant (W p V) ℚ from (gaussianRotationOnSheaf p g).hom.app (op V) a) x =
      a (restrictedRotation p V g x) := rfl

theorem orderedRotations_card : Fintype.card OrderedRotations = 1536 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]
  decide

/-- The scalar matches the degree of the compact Gaussian map. -/
theorem gaussianSheafUnit_trace : gaussianSheafUnit p ≫ gaussianSheafTrace p = 1536 • 𝟙 (L p) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change LocallyConstant V.unop ℚ at a
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := restrictedQ_surjective p V.unop y
  change traceSection p V.unop (a.comap (restrictedQ p V.unop)) (restrictedQ p V.unop x) =
    1536 • a (restrictedQ p V.unop x)
  rw [traceSection_apply]
  have h (g : OrderedRotations) : restrictedQ p V.unop (restrictedRotation p V.unop g x) =
      restrictedQ p V.unop x :=
    Subtype.ext (gaussianRotation_descends p g x.val)
  change (∑ g : OrderedRotations, a (restrictedQ p V.unop (restrictedRotation p V.unop g x))) =
    1536 • a (restrictedQ p V.unop x)
  simp only [h, Finset.sum_const, Finset.card_univ, orderedRotations_card]

/-- The trace followed by pullback is the full orbit operator, including
stabilizer multiplicities. -/
theorem gaussianSheafTrace_unit :
    gaussianSheafTrace p ≫ gaussianSheafUnit p = ∑ g : OrderedRotations, gaussianRotationOnSheaf p g := by
  classical
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change LocallyConstant (W p V.unop) ℚ at a
  apply LocallyConstant.ext
  intro x
  change traceSection p V.unop a (restrictedQ p V.unop x) = _
  rw [traceSection_apply]
  induction (Finset.univ : Finset OrderedRotations) using Finset.induction_on with
  | empty => rfl
  | @insert g S hg hS =>
      simp only [Finset.sum_insert hg]
      change _ = a (restrictedRotation p V.unop g x) + _
      rw [hS]
      rfl

theorem gaussianSheafUnit_rotation (g : OrderedRotations) :
    gaussianSheafUnit p ≫ gaussianRotationOnSheaf p g = gaussianSheafUnit p := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change LocallyConstant V.unop ℚ at a
  apply LocallyConstant.ext
  intro x
  change a (restrictedQ p V.unop (restrictedRotation p V.unop g x)) =
    a (restrictedQ p V.unop x)
  exact congrArg a (Subtype.ext (gaussianRotation_descends p g x.val))

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).isRightAdjoint

private abbrev H (n : ℤ) : RationalSheaves (Tgt p) ⥤ ModuleCat.{0} ℚ :=
  DerivedCategory.Plus.singleFunctor (RationalSheaves (Tgt p)) 0 ⋙ rationalHypercohomology (Tgt p) n

local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (X : TopCat.{0}) (n : ℤ) : (rationalHypercohomology X n).Additive := by
  change ((rationalGlobalSections X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n).Additive
  infer_instance

/-- The cohomology of the descended coefficient sheaf, identified with
the ordinary cohomology of the actual finite source by the exact direct image. -/
def gaussianOrbitCohomologySource (n : ℤ) :
    (H p n).obj (M p) ≅ rationalSheafCohomology (Src p) n (constantRationalSheaf (Src p)) :=
  (H p n).mapIso ((rationalSheafPushforward (q p)).mapIso
    (constantModuleIso (Src p) (ModuleCat.of ℚ ℚ)).symm) ≪≫
    gaussianFiniteDirectImageCohomology p n

/-- Pullback in ordinary rational sheaf cohomology, obtained from the
constant-sheaf unit and the exact finite direct image of the actual map. -/
def gaussianRationalSheafPullback (n : ℤ) :
    rationalSheafCohomology (Tgt p) n (constantRationalSheaf (Tgt p)) ⟶
      rationalSheafCohomology (Src p) n (constantRationalSheaf (Src p)) :=
  (H p n).map (constantSheafRestriction (q p)) ≫ (gaussianFiniteDirectImageCohomology p n).hom

theorem gaussianRationalSheafPullback_normalized (n : ℤ) :
    (H p n).map (constantModuleIso (Tgt p) (ModuleCat.of ℚ ℚ)).hom ≫
      (H p n).map (gaussianSheafUnit p) ≫ (gaussianOrbitCohomologySource p n).hom =
        gaussianRationalSheafPullback p n := by
  let F := rationalSheafPushforward (q p)
  let c : constantRationalSheaf (Src p) ≅ LC (Src p) :=
    constantModuleIso (Src p) (ModuleCat.of ℚ ℚ)
  let d : constantRationalSheaf (Tgt p) ≅ L p :=
    constantModuleIso (Tgt p) (ModuleCat.of ℚ ℚ)
  have h : (d.hom ≫ gaussianSheafUnit p) ≫ F.map c.inv = constantSheafRestriction (q p) := by
    rw [← gaussianSheafUnit_constant, Category.assoc]
    change constantSheafRestriction (q p) ≫ F.map c.hom ≫ F.map c.inv = _
    have he := (F.mapIso c).hom_inv_id
    change F.map c.hom ≫ F.map c.inv = 𝟙 _ at he
    rw [he, Category.comp_id]
  change (H p n).map d.hom ≫ (H p n).map (gaussianSheafUnit p) ≫
    ((H p n).map (F.map c.inv) ≫ (gaussianFiniteDirectImageCohomology p n).hom) =
      (H p n).map (constantSheafRestriction (q p)) ≫ (gaussianFiniteDirectImageCohomology p n).hom
  simp only [← Category.assoc, ← Functor.map_comp, h]

theorem gaussianCohomologyUnit_trace (n : ℤ) :
    (H p n).map (gaussianSheafUnit p) ≫ (H p n).map (gaussianSheafTrace p) =
      1536 • 𝟙 ((H p n).obj (L p)) := by
  rw [← Functor.map_comp, gaussianSheafUnit_trace, Functor.map_nsmul]
  exact congrArg (fun f => (1536 : ℕ) • f) ((H p n).map_id (L p))

theorem gaussianCohomologyTrace_unit (n : ℤ) :
    (H p n).map (gaussianSheafTrace p) ≫ (H p n).map (gaussianSheafUnit p) =
      ∑ g : OrderedRotations, (H p n).map (gaussianRotationOnSheaf p g) := by
  rw [← Functor.map_comp, gaussianSheafTrace_unit, Functor.map_sum]

/-- Rational cohomology descends precisely on the invariant subspace
for the full rotation-permutation action on this finite direct image. -/
theorem gaussianCohomology_invariantDescent (n : ℤ) (a : (H p n).obj (M p)) :
    (∃ b : (H p n).obj (L p), (H p n).map (gaussianSheafUnit p) b = a) ↔
      ∀ g : OrderedRotations, (H p n).map (gaussianRotationOnSheaf p g) a = a := by
  constructor
  · rintro ⟨b, rfl⟩ g
    have h := congrArg ((H p n).map) (gaussianSheafUnit_rotation p g)
    rw [Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h b
  · intro h
    let u := (H p n).map (gaussianSheafUnit p)
    let t := (H p n).map (gaussianSheafTrace p)
    have he := ConcreteCategory.congr_hom (gaussianCohomologyTrace_unit p n) a
    change u (t a) = _ at he
    have hn : u (t a) = (1536 : ℚ) • a := by
      rw [he]
      change ((∑ g : OrderedRotations, (H p n).map (gaussianRotationOnSheaf p g)).hom) a =
        (1536 : ℚ) • a
      rw [show ((∑ g : OrderedRotations, (H p n).map (gaussianRotationOnSheaf p g)).hom) =
        ∑ g : OrderedRotations, ((H p n).map (gaussianRotationOnSheaf p g)).hom by simp]
      have hn' (g : OrderedRotations) : ((H p n).map (gaussianRotationOnSheaf p g)).hom a = a := h g
      simp only [LinearMap.sum_apply, hn', Finset.sum_const,
        Finset.card_univ, orderedRotations_card, ← Nat.cast_smul_eq_nsmul ℚ]
      norm_num
    refine ⟨(1536 : ℚ)⁻¹ • t a, ?_⟩
    change u.hom ((1536 : ℚ)⁻¹ • t a) = a
    rw [map_smul, show u.hom (t a) = (1536 : ℚ) • a from hn, smul_smul]
    norm_num

#print axioms gaussianSheafTrace_unit
#print axioms gaussianSheafUnit_trace
#print axioms gaussianSheafUnit_rotation
#print axioms gaussianOrbitCohomologySource
#print axioms gaussianCohomology_invariantDescent

end

end MumfordUpstream.GaussianWeierstrassScheme
