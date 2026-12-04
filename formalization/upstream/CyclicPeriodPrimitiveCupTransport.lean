import MumfordUpstream.CyclicPeriodPrimitiveCupNondegenerate

/-! Deck-equivariant compact markings compare the primitive Poincaré
pairings by a nonzero rational scalar. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (b : CoverType) {p q : IncidenceIndex → ℂ} (hp : Function.Injective p) (hq : Function.Injective q)

private abbrev V (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) := compactPeriodVariety b p h
private abbrev X (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) :=
  schemePointSpace (V b p h).toOver

theorem compactPeriodRationalH2_finrank (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    finrank ℚ ((V b p hp).rationalCohomology 2) = 1 := by
  let C := V b p hp
  let : PathConnectedSpace C.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  have h := rationalTop_finrank C
  rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp] at h
  exact h

theorem compactPeriodRationalTopTrace_injective (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) : Function.Injective (compactPeriodRationalTopTrace b p hp) := by
  let C := V b p hp
  let : PathConnectedSpace C.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  let hd : 2 = 2 * C.complexDimension := by rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp]
  show Function.Injective ((rationalTopEvaluation C).comp
    (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) hd))
  apply (rationalTopEvaluation_injective C).comp
  have hCast {d : ℕ} (he : 2 = d) : Function.Injective
      (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) he) := by
    subst d
    exact Function.injective_id
  exact hCast hd

private theorem compactPeriodRationalTopTrace_scale_of_marking (g : X b p hp ≃ₜ X b q hq) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ z : (V b q hq).rationalCohomology 2,
      compactPeriodRationalTopTrace b p hp
        (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (TopCat.isoOfHomeo g).hom 2 z) =
          c * compactPeriodRationalTopTrace b q hq z := by
  let G := TopCat.isoOfHomeo g
  let F := ((Functor.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) 2).mapIso G.op).toLinearEquiv
  let tP := compactPeriodRationalTopTrace b p hp
  let tQ := compactPeriodRationalTopTrace b q hq
  have hDim := compactPeriodRationalH2_finrank b q hq
  obtain ⟨v,hv,_⟩ := finrank_eq_one_iff'.mp hDim
  have hqv : tQ v ≠ 0 := by
    intro hz
    exact hv (compactPeriodRationalTopTrace_injective b q hq (hz.trans (map_zero _).symm))
  have hpv : tP (F v) ≠ 0 := by
    intro hz
    have h := compactPeriodRationalTopTrace_injective b p hp (hz.trans (map_zero _).symm)
    exact hv (F.injective (h.trans (map_zero _).symm))
  let c := tP (F v) / tQ v
  refine ⟨c,div_ne_zero hpv hqv,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hDim z
  change tP (F (a • v)) = c * tQ (a • v)
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm c, show c * tQ v = tP (F v) from div_mul_cancel₀ _ hqv]

private theorem aeval_intertwines {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (F : A →ₗ[ℚ] B) (T : End ℚ A) (S : End ℚ B) (h : ∀ x, F (T x) = S (F x)) (r : ℚ[X]) (x : A) :
    F (aeval T r x) = aeval S r (F x) := by
  have hPow (n : ℕ) : F ((T ^ n) x) = (S ^ n) (F x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h, ih]
  induction r using Polynomial.induction_on' with
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul, hPow]

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) := compactPeriodRationalPrimitiveProjector b p hp ζ hζ

private abbrev T (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) := compactPeriodRationalDeck b p hp ζ hζ

private abbrev D (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom

/-- A single actual compact marking compares both primitive Poincaré forms
and their intrinsic deck Hermitian forms by the same rational scalar. -/
theorem compactPrimitiveHermitian_scale_of_marking (g : X b p hp ≃ₜ X b q hq)
    (hg : ∀ x, g (D b p hp ζ hζ x) = D b q hq ζ hζ (g x)) :
    ∃ (e : (P b q hq ζ hζ).range ≃ₗ[ℚ] (P b p hp ζ hζ).range) (c : ℚ), c ≠ 0 ∧
      (∀ x, (e x).val = Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (TopCat.isoOfHomeo g).hom 1 x.val) ∧
      (∀ a x, compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a (e x) =
        e (compactPeriodPrimitiveDeckFieldAction b q hq ζ hζ a x)) ∧
      (∀ x y, compactPrimitiveRationalCup b p hp ζ hζ (e x) (e y) =
        c * compactPrimitiveRationalCup b q hq ζ hζ x y) ∧
      ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
        algebraMap ℚ (PrimitiveDeckField b) c * compactPrimitiveHermitian b q hq ζ hζ x y := by
  let G := TopCat.isoOfHomeo g
  let F := ((Functor.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) 1).mapIso G.op).toLinearEquiv
  let Pp := P b p hp ζ hζ
  let Pq := P b q hq ζ hζ
  let Dp : X b p hp ⟶ X b p hp := D b p hp ζ hζ
  let Dq : X b q hq ⟶ X b q hq := D b q hq ζ hζ
  have hNat : Dp ≫ G.hom = G.hom ≫ Dq := TopCat.ext hg
  have hT (x : (V b q hq).rationalCohomology 1) : F (T b q hq ζ hζ x) = T b p hp ζ hζ (F x) := by
    have h := congrArg (fun t : X b p hp ⟶ X b q hq =>
      Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) t 1) hNat
    rw [Functor.singularCohomologyPullback_comp, Functor.singularCohomologyPullback_comp] at h
    exact ConcreteCategory.congr_hom h.symm x
  have hP (x : (V b q hq).rationalCohomology 1) : F (Pq x) = Pp (F x) :=
    aeval_intertwines F.toLinearMap _ _ hT (primitiveDeckProjectorPolynomial b) x
  let L := (F.toLinearMap.comp Pq.range.subtype).codRestrict Pp.range fun u => by
    obtain ⟨x,hx⟩ := u.property
    exact ⟨F x, (hP x).symm.trans (congrArg F hx)⟩
  have hInjective : Function.Injective L := fun _ _ h => Subtype.ext (F.injective (congrArg Subtype.val h))
  have hSurjective : Function.Surjective L := by
    intro u
    obtain ⟨v,hv⟩ := u.property
    obtain ⟨x,rfl⟩ := F.surjective v
    refine ⟨⟨Pq x,⟨x,rfl⟩⟩,Subtype.ext ?_⟩
    exact (hP x).trans hv
  let e := LinearEquiv.ofBijective L ⟨hInjective,hSurjective⟩
  let r := primitiveDeckRoot b
  let R := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ
  let S := compactPeriodPrimitiveDeckFieldAction b q hq ζ hζ
  have hR (z : Pq.range) : R r (e z) = e (S r z) := by
    have hR : R r = compactPeriodPrimitiveDeck b p hp ζ hζ := compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ
    have hS : S r = compactPeriodPrimitiveDeck b q hq ζ hζ := compactPeriodPrimitiveDeckFieldAction_root b q hq ζ hζ
    rw [hR,hS]
    apply Subtype.ext
    exact (hT z.val).symm
  have hField (a : PrimitiveDeckField b) (x : Pq.range) : R a (e x) = e (S a x) := by
    obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective a
    have hA := aeval_intertwines e.toLinearMap (S r) (R r) (fun y => (hR y).symm) z x
    change compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (AdjoinRoot.mk (primitiveDeckFactor b) z) (e x) =
      e (compactPeriodPrimitiveDeckFieldAction b q hq ζ hζ (AdjoinRoot.mk (primitiveDeckFactor b) z) x)
    rw [compactPeriodPrimitiveDeckFieldAction_mk, compactPeriodPrimitiveDeckFieldAction_mk]
    have hR' : R r = compactPeriodPrimitiveDeck b p hp ζ hζ := compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ
    have hS' : S r = compactPeriodPrimitiveDeck b q hq ζ hζ := compactPeriodPrimitiveDeckFieldAction_root b q hq ζ hζ
    rw [hS',hR'] at hA
    exact hA.symm
  obtain ⟨c,hc,hScale⟩ := compactPeriodRationalTopTrace_scale_of_marking b hp hq g
  have hCup (x y : Pq.range) : compactPrimitiveRationalCup b p hp ζ hζ (e x) (e y) =
      c * compactPrimitiveRationalCup b q hq ζ hζ x y := by
    change compactPeriodRationalTopTrace b p hp (singularCohomologyCup (R := ℚ) (X b p hp) 1 1 (F x.val) (F y.val)) =
      c * compactPeriodRationalTopTrace b q hq (singularCohomologyCup (R := ℚ) (X b q hq) 1 1 x.val y.val)
    have hCup : Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) G.hom 2
      (singularCohomologyCup (R := ℚ) (X b q hq) 1 1 x.val y.val) =
        singularCohomologyCup (R := ℚ) (X b p hp) 1 1 (F x.val) (F y.val) :=
      singularCohomologyCup_pullback (R := ℚ) G.hom 1 1 x.val y.val
    exact (congrArg (compactPeriodRationalTopTrace b p hp) hCup).symm.trans (hScale _)
  refine ⟨e,c,hc,fun _ => rfl,hField,hCup,?_⟩
  · intro x y
    let θ := primitiveDeckImaginary b
    change algebraMap ℚ _ (compactPrimitiveRationalCup b p hp ζ hζ (R θ (e x)) (e y)) +
      θ * algebraMap ℚ _ (compactPrimitiveRationalCup b p hp ζ hζ (e x) (e y)) =
        algebraMap ℚ _ c * (algebraMap ℚ _ (compactPrimitiveRationalCup b q hq ζ hζ (S θ x) y) +
          θ * algebraMap ℚ _ (compactPrimitiveRationalCup b q hq ζ hζ x y))
    rw [hField θ x]
    rw [hCup, hCup, map_mul, map_mul]
    ring

#print axioms compactPrimitiveHermitian_scale_of_marking

end

end MumfordUpstream.CyclicPeriodCompactCurve
