import OAI.AlgebraicTopology.Cohomology.Singular.Formulas
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

/-! # Rational cohomology of a finite simplicial orbit quotient

The native cochain transfer averages over the translates of a lift of a
simplex. Its pullback is the group average and its composition with
pullback is the identity. All maps are on the ordinary rational
simplicial cochains and their homology.
-/

namespace Mumford.SimplicialQuotientTransfer

noncomputable section

open CategoryTheory Opposite
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Cochains (X : SSet.{0}) := Basic.simplicialCochains X Q

/-- An actual simplicial orbit map for a finite action. The degrees are
surjective, with every fiber a single orbit. -/
structure OrbitQuotient (G : Type*) [Group G] (X Y : SSet.{0}) where
  projection : X ⟶ Y
  action : G → (X ⟶ X)
  action_one : action 1 = 𝟙 X
  action_mul : ∀ g h, action (g * h) = action h ≫ action g
  projection_invariant : ∀ g, action g ≫ projection = projection
  surjective : ∀ n, Function.Surjective (projection.app (op ⦋n⦌))
  fiber_orbit : ∀ (n : ℕ) (s t : X _⦋n⦌), projection.app (op ⦋n⦌) s = projection.app (op ⦋n⦌) t →
    ∃ g, (action g).app (op ⦋n⦌) s = t

private def coordinates (X : SSet.{0}) (n : ℕ) : (Cochains X).X n ≃ₗ[ℚ] (X _⦋n⦌ → ℚ) :=
  (Coefficients.degreewiseFunctionIso X Q n).toLinearEquiv

private abbrev cochainPull {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (Cochains Y).X n →ₗ[ℚ] (Cochains X).X n :=
  ((Functor.simplicialPullback Q f).f n).hom

private theorem coordinates_pull {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (Cochains Y).X n) (s : X _⦋n⦌) :
    coordinates X n (cochainPull f n c) s = coordinates Y n c (f.app (op ⦋n⦌) s) :=
  Formulas.degreewiseFunctionIso_pullback Q f c s

private theorem cochainPull_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : (Cochains Z).X n) : cochainPull (f ≫ g) n c = cochainPull f n (cochainPull g n c) := by
  change ((Functor.simplicialPullback Q (f ≫ g)).f n) c = _
  rw [Functor.simplicialPullback_comp]
  rfl

private theorem cochainPull_comm {X Y : SSet.{0}} (f : X ⟶ Y) (n m : ℕ) (c : (Cochains Y).X n) :
    (Cochains X).d n m (cochainPull f n c) = cochainPull f m ((Cochains Y).d n m c) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom ((Functor.simplicialPullback Q f).comm n m) c

namespace OrbitQuotient

variable {G : Type*} [Group G] [Fintype G] {X Y : SSet.{0}} (D : OrbitQuotient G X Y)

private theorem cardinality_ne_zero : (Fintype.card G : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

private def average (n : ℕ) : (Cochains X).X n →ₗ[ℚ] (Cochains X).X n :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, cochainPull (D.action g) n

private theorem average_apply (n : ℕ) (c : (Cochains X).X n) :
    average D n c = (Fintype.card G : ℚ)⁻¹ • ∑ g : G, cochainPull (D.action g) n c := by
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem average_fixed (n : ℕ) (c : (Cochains X).X n) (h : G) :
    cochainPull (D.action h) n (average D n c) = average D n c := by
  simp only [average_apply, map_smul, map_sum]
  apply congrArg ((Fintype.card G : ℚ)⁻¹ • ·)
  calc
    (∑ g : G, cochainPull (D.action h) n (cochainPull (D.action g) n c)) =
        ∑ g : G, cochainPull (D.action (g * h)) n c := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← cochainPull_comp, ← D.action_mul]
    _ = _ := Equiv.sum_comp (Equiv.mulRight h) (fun g => cochainPull (D.action g) n c)

private theorem average_eq_of_fixed (n : ℕ) (c : (Cochains X).X n)
    (h : ∀ g : G, cochainPull (D.action g) n c = c) : average D n c = c := by
  simp only [average_apply, h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (cardinality_ne_zero (G := G))]

private theorem average_comm (n m : ℕ) (c : (Cochains X).X n) :
    (Cochains X).d n m (average D n c) = average D m ((Cochains X).d n m c) := by
  simp only [average_apply, map_smul, map_sum, cochainPull_comm]

omit [Fintype G] in
private theorem projectionPull_injective (n : ℕ) : Function.Injective (cochainPull D.projection n) := by
  intro a b hab
  apply (coordinates Y n).injective
  funext t
  obtain ⟨s, rfl⟩ := D.surjective n t
  simpa only [coordinates_pull] using congrArg (fun x => coordinates X n x s) hab

private def liftSimplex (n : ℕ) (t : Y _⦋n⦌) : X _⦋n⦌ := (D.surjective n t).choose

omit [Fintype G] in
private theorem projection_liftSimplex (n : ℕ) (t : Y _⦋n⦌) :
    D.projection.app (op ⦋n⦌) (liftSimplex D n t) = t := (D.surjective n t).choose_spec

private def transferDegree (n : ℕ) : (Cochains X).X n →ₗ[ℚ] (Cochains Y).X n :=
  (coordinates Y n).symm.toLinearMap.comp
    ((LinearMap.funLeft ℚ ℚ (liftSimplex D n)).comp ((coordinates X n).toLinearMap.comp (average D n)))

private theorem coordinates_transferDegree (n : ℕ) (c : (Cochains X).X n) (t : Y _⦋n⦌) :
    coordinates Y n (transferDegree D n c) t = coordinates X n (average D n c) (liftSimplex D n t) := by
  simp only [transferDegree, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem projectionPull_transferDegree (n : ℕ) (c : (Cochains X).X n) :
    cochainPull D.projection n (transferDegree D n c) = average D n c := by
  apply (coordinates X n).injective
  funext s
  rw [coordinates_pull, coordinates_transferDegree]
  let t := D.projection.app (op ⦋n⦌) s
  obtain ⟨g, hg⟩ := D.fiber_orbit n s (liftSimplex D n t) (projection_liftSimplex D n t).symm
  have h := congrArg (fun v => coordinates X n v s) (average_fixed D n c g)
  rw [coordinates_pull, hg] at h
  exact h

/-- The native cochain transfer from the orbit space projection. -/
def transfer : Cochains X ⟶ Cochains Y where
  f n := ModuleCat.ofHom (transferDegree D n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply projectionPull_injective D m
    change cochainPull D.projection m ((Cochains Y).d n m (transferDegree D n c)) =
      cochainPull D.projection m (transferDegree D m ((Cochains X).d n m c))
    rw [← cochainPull_comm, projectionPull_transferDegree, projectionPull_transferDegree, average_comm]

/-- Transfer followed by pullback acts by rational averaging on cochains. -/
theorem transfer_comp_pullback_apply (n : ℕ) (c : (Cochains X).X n) :
    (Functor.simplicialPullback Q D.projection).f n ((transfer D).f n c) =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (Functor.simplicialPullback Q (D.action g)).f n c :=
  (projectionPull_transferDegree D n c).trans (average_apply D n c)

/-- Pullback followed by transfer is the identity on the quotient cochains. -/
theorem pullback_comp_transfer : Functor.simplicialPullback Q D.projection ≫ transfer D = 𝟙 (Cochains Y) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply projectionPull_injective D n
  change cochainPull D.projection n (transferDegree D n (cochainPull D.projection n c)) =
    cochainPull D.projection n c
  rw [projectionPull_transferDegree]
  apply average_eq_of_fixed
  intro g
  rw [← cochainPull_comp, D.projection_invariant]

/-- Pullback on the homology of the native rational cochain complex. -/
def cohomologyPull {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    (Cochains T).homology n →ₗ[ℚ] (Cochains S).homology n :=
  (HomologicalComplex.homologyMap (Functor.simplicialPullback Q f) n).hom

private theorem cohomologyPull_comp {S T U : SSet.{0}} (f : S ⟶ T) (g : T ⟶ U)
    (n : ℕ) (c : (Cochains U).homology n) :
    cohomologyPull (f ≫ g) n c = cohomologyPull f n (cohomologyPull g n c) := by
  unfold cohomologyPull
  rw [Functor.simplicialPullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

omit [Fintype G] in
/-- The fixed classes under all elements of the action. -/
def fixedCohomology (n : ℕ) : Submodule ℚ ((Cochains X).homology n) where
  carrier := {a | ∀ g : G, cohomologyPull (D.action g) n a = a}
  zero_mem' g := map_zero _
  add_mem' ha hb g := by simp only [map_add, ha g, hb g]
  smul_mem' c _ ha g := by simp only [map_smul, ha g]

def cohomologyTransfer (n : ℕ) : (Cochains X).homology n →ₗ[ℚ] (Cochains Y).homology n :=
  (HomologicalComplex.homologyMap (transfer D) n).hom

theorem cohomologyTransfer_leftInverse (n : ℕ) :
    Function.LeftInverse (cohomologyTransfer D n) (cohomologyPull D.projection n) := by
  intro a
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) (pullback_comp_transfer D)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
  change (HomologicalComplex.homologyMap (transfer D) n)
    ((HomologicalComplex.homologyMap (Functor.simplicialPullback Q D.projection) n) a) = a
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using ConcreteCategory.congr_hom h a

private def averagedCocycle (n : ℕ) (c : Representatives.cochainCocycles (Cochains X) n) :
    Representatives.cochainCocycles (Cochains X) n :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G,
    RepresentativesNaturality.cochainCocycleMap (Functor.simplicialPullback Q (D.action g)) n c

private theorem averagedCocycle_val (n : ℕ) (c : Representatives.cochainCocycles (Cochains X) n) :
    (averagedCocycle D n c : (Cochains X).X n) = average D n c := by
  rw [average_apply]
  simp only [averagedCocycle, Submodule.coe_smul, Submodule.coe_sum,
    RepresentativesNaturality.cochainCocycleMap_val]

private theorem averagedCocycle_class (n : ℕ) (c : Representatives.cochainCocycles (Cochains X) n) :
    Representatives.cochainClass (Cochains X) n (averagedCocycle D n c) =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, cohomologyPull (D.action g) n
        (Representatives.cochainClass (Cochains X) n c) := by
  simp only [averagedCocycle, map_smul, map_sum, ← RepresentativesNaturality.cochainClass_naturality,
    cohomologyPull]

/-- The transfer identity on actual simplicial cohomology classes. -/
theorem cohomologyPull_transfer_eq_average (n : ℕ) (a : (Cochains X).homology n) :
    cohomologyPull D.projection n (cohomologyTransfer D n a) =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, cohomologyPull (D.action g) n a := by
  obtain ⟨c, rfl⟩ := Representatives.cochainClass_surjective (Cochains X) n a
  have hcocycle : RepresentativesNaturality.cochainCocycleMap (Functor.simplicialPullback Q D.projection) n
      (RepresentativesNaturality.cochainCocycleMap (transfer D) n c) = averagedCocycle D n c := by
    apply Subtype.ext
    rw [averagedCocycle_val]
    exact projectionPull_transferDegree D n c
  change (HomologicalComplex.homologyMap (Functor.simplicialPullback Q D.projection) n)
    ((HomologicalComplex.homologyMap (transfer D) n) (Representatives.cochainClass (Cochains X) n c)) = _
  rw [RepresentativesNaturality.cochainClass_naturality,
    RepresentativesNaturality.cochainClass_naturality, hcocycle]
  exact averagedCocycle_class D n c

theorem cohomologyPull_transfer_eq_of_fixed (n : ℕ) (a : fixedCohomology D n) :
    cohomologyPull D.projection n (cohomologyTransfer D n a) = a := by
  have ha (g : G) : cohomologyPull (D.action g) n (a : (Cochains X).homology n) = a := a.property g
  simp only [cohomologyPull_transfer_eq_average, ha, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (cardinality_ne_zero (G := G))]

/-- Rational cohomology of the orbit space is identified by pullback with
the fixed submodule of the cohomology of the original simplicial set. -/
def cohomologyEquivFixed (n : ℕ) : (Cochains Y).homology n ≃ₗ[ℚ] fixedCohomology D n := by
  let f := (cohomologyPull D.projection n).codRestrict (fixedCohomology D n) fun a g => by
    rw [← cohomologyPull_comp, D.projection_invariant]
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    exact (cohomologyTransfer_leftInverse D n).injective (congrArg Subtype.val h)
  · intro a
    exact ⟨cohomologyTransfer D n a, Subtype.ext (cohomologyPull_transfer_eq_of_fixed D n a)⟩

@[simp] theorem cohomologyEquivFixed_apply (n : ℕ) (a : (Cochains Y).homology n) :
    (cohomologyEquivFixed D n a : (Cochains X).homology n) = cohomologyPull D.projection n a := rfl

@[simp] theorem cohomologyEquivFixed_symm_apply (n : ℕ) (a : fixedCohomology D n) :
    (cohomologyEquivFixed D n).symm a = cohomologyTransfer D n a := by
  apply (cohomologyEquivFixed D n).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (cohomologyPull_transfer_eq_of_fixed D n a).symm

#print axioms transfer_comp_pullback_apply
#print axioms pullback_comp_transfer
#print axioms cohomologyTransfer_leftInverse
#print axioms cohomologyPull_transfer_eq_average
#print axioms cohomologyPull_transfer_eq_of_fixed
#print axioms cohomologyEquivFixed
#print axioms cohomologyEquivFixed_symm_apply

end OrbitQuotient

end

end Mumford.SimplicialQuotientTransfer
