import MumfordUpstream.GaussianWeierstrassSurjectivity
import OAI.AlgebraicGeometry.ComplexPoints.AffineDensity
import OAI.AlgebraicGeometry.Cycles.Functoriality.RestrictionDegree

/-! Computing the generic residue degree from the actual finite affine
Weierstrass map and its distinct-root complex fibres. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Set Polynomial
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianBoundaryParameter
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 5000

private abbrev A := OrderedAffineRing
private abbrev B := WeierstrassOpenRing

attribute [local instance] orderedWeierstrassAlgebra

variable (p : IncidenceIndex → ℂ)

private theorem affineIntegral (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R] :
    IsIntegral (affineSchemeOver ℂ R).left :=
  inferInstanceAs (IsIntegral (Spec (.of R)))

private theorem targetIntegral : IsIntegral (affineSchemeOver ℂ (B p)).left :=
  affineIntegral (B p)

private theorem exists_distinct_orderedPoint :
    ∃ a : OrderedOpen p, Function.Injective (orderedParameter a) := by
  obtain ⟨t₀, ht₀⟩ := (Set.finite_range p).exists_notMem
  obtain ⟨t₁, ht₁⟩ := ((Set.finite_range p).insert t₀).exists_notMem
  obtain ⟨t₂, ht₂⟩ := (((Set.finite_range p).insert t₀).insert t₁).exists_notMem
  have h₁ : t₁ ≠ t₀ ∧ t₁ ∉ Set.range p := by simpa only [mem_insert_iff, not_or] using ht₁
  have h₂ : t₂ ≠ t₁ ∧ t₂ ≠ t₀ ∧ t₂ ∉ Set.range p := by simpa only [mem_insert_iff, not_or] using ht₂
  let t : Fin 3 → ℂ := ![t₀, t₁, t₂]
  have hAvoid (i : Fin 3) : t i ∉ Set.range p := by
    fin_cases i
    · exact ht₀
    · exact h₁.2
    · exact h₂.2.2
  have ht : Function.Injective t := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact (h₁.1 h).elim
      | exact (h₁.1 h.symm).elim
      | exact (h₂.1 h).elim
      | exact (h₂.1 h.symm).elim
      | exact (h₂.2.1 h).elim
      | exact (h₂.2.1 h.symm).elim
  choose r hr using fun i : Fin 3 => IsAlgClosed.exists_pow_nat_eq
    ((coverBranchPolynomial .gaussian p).eval (t i)) (by decide : 0 < 4)
  let c (i : Fin 3) : unbranchedCover .gaussian p :=
    ⟨(t i, r i), hAvoid i, hr i⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 2)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (8 : ℂ) (by decide : 0 < 4)
  let a : OrderedOpen p :=
    (c, ⟨(1, y), by norm_num, by norm_num [hy]⟩, ⟨(2, z), by norm_num, by norm_num, by norm_num [hz]⟩)
  exact ⟨a, ht⟩

private theorem affineCharacter_nonempty : Nonempty (affineComplexPoints (A p)) := by
  obtain ⟨a, _⟩ := exists_distinct_orderedPoint p
  exact ⟨(orderedCharacterEquiv p).symm a⟩

private theorem fieldCharacter_nonempty : Nonempty (affineComplexPoints (B p)) := by
  obtain ⟨χ⟩ := affineCharacter_nonempty p
  exact ⟨χ.comp (weierstrassOpenMapAlgHom p)⟩

private theorem weierstrassOpenRing_finiteType : Algebra.FiniteType ℂ (B p) := by
  have h₁ : Algebra.FiniteType ℂ (WeierstrassRing p) := inferInstance
  have h₂ : Algebra.FiniteType (WeierstrassRing p) (B p) :=
    RingHom.finiteType_algebraMap.mp
      (RingHom.finiteType_holdsForLocalizationAway (B p) (weierstrassDenominator p))
  exact h₁.trans h₂

set_option backward.isDefEq.respectTransparency true in
theorem weierstrassOpenMapAlgHom_injective : Function.Injective (weierstrassOpenMapAlgHom p) := by
  let : Nonempty (affineComplexPoints (B p)) := fieldCharacter_nonempty p
  let : Algebra.FiniteType ℂ (B p) := weierstrassOpenRing_finiteType p
  let : IsDomain (B p) := weierstrassOpenRing_isDomain p
  apply (injective_iff_map_eq_zero (weierstrassOpenMapAlgHom p)).mpr
  intro v hv
  by_contra hn
  have h := ComplexPoints.AffineDensity.ClosednessConstruction.dense_affine_principal_open v hn
  obtain ⟨χ, hχ⟩ := h.nonempty
  obtain ⟨φ, hφ⟩ := weierstrassOpenMap_character_surjective p χ
  apply hχ
  rw [← hφ, AlgHom.comp_apply, hv, map_zero]

private theorem orderedAffineRing_isDomain (hp : Function.Injective p) : IsDomain (A p) := by
  let : IsIntegral (Spec (.of (A p))) := gaussianOrderedAffine_isIntegral p hp
  let e := (Scheme.ΓSpecIso (.of (A p))).commRingCatIsoToRingEquiv.symm
  exact e.injective.isDomain e.toRingHom

private theorem source_finiteType : Algebra.FiniteType ℂ (A p) := by
  let : Smooth (affineSchemeOver ℂ (A p)).hom := gaussianOrderedAffine_smooth p
  exact RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (inferInstance : LocallyOfFiniteType (affineSchemeOver ℂ (A p)).hom))

private theorem affineSchemeDimension (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R] :
    letI : IsIntegral (affineSchemeOver ℂ R).left := affineIntegral R
    Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
      (affineSchemeOver ℂ R).hom = (Algebra.trdeg ℂ R).toNat := by
  let X := affineSchemeOver ℂ R
  let : IsIntegral X.left := affineIntegral R
  let : IsAffine X.left := inferInstanceAs (IsAffine (Spec (.of R)))
  let : Nonempty (⊤ : X.left.Opens) := ⟨⟨genericPoint X.left, trivial⟩⟩
  let := Foundations.Scheme.SpecScalarTransport.specSectionScalarAlgebra X.hom (⊤ : X.left.Opens)
  let e : Γ(X.left, ⊤) ≃ₐ[ℂ] R := {
    toRingEquiv := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv,
    commutes' c := by
      let f := CommRingCat.ofHom (algebraMap ℂ R)
      have h := Scheme.ΓSpecIso_inv_naturality f
      have he : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Spec.map f).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of R)).hom = f := by
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) c }
  have h := Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension_eq_affineSections
    X.hom (⊤ : X.left.Opens) (isAffineOpen_top X.left)
  exact h.trans (congrArg Cardinal.toNat (le_antisymm
    (trdeg_le_of_injective e.toAlgHom e.injective)
    (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)))

private theorem equal_trdeg_of_integralExtension {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
    [IsScalarTower ℂ R S] (hinj : Function.Injective (algebraMap R S)) (hInt : Algebra.IsIntegral R S) :
    Algebra.trdeg ℂ R = Algebra.trdeg ℂ S := by
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  let : Algebra.IsIntegral R S := hInt
  let : Algebra.IsAlgebraic R S := inferInstance
  have h := trdeg_add_eq ℂ R (A := S)
  simpa only [show Algebra.trdeg R S = 0 from trdeg_eq_zero, add_zero] using h

private theorem source_target_dimension (hp : Function.Injective p) :
    letI : IsIntegral (affineSchemeOver ℂ (A p)).left := gaussianOrderedAffine_isIntegral p hp
    letI : IsIntegral (affineSchemeOver ℂ (B p)).left := targetIntegral p
    Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
        (affineSchemeOver ℂ (B p)).hom =
      Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension
        (affineSchemeOver ℂ (A p)).hom := by
  let : IsDomain (A p) := orderedAffineRing_isDomain p hp
  have hinj : Function.Injective (algebraMap (B p) (A p)) := weierstrassOpenMapAlgHom_injective p
  have hd : Algebra.trdeg ℂ (B p) = Algebra.trdeg ℂ (A p) :=
    equal_trdeg_of_integralExtension (R := B p) (S := A p) hinj (orderedAffine_isIntegral p)
  exact (affineSchemeDimension (B p)).trans
    ((congrArg Cardinal.toNat hd).trans (affineSchemeDimension (A p)).symm)

theorem gaussianWeierstrassOpenMap_genericPoint (hp : Function.Injective p) :
    letI : IsIntegral (affineSchemeOver ℂ (A p)).left := gaussianOrderedAffine_isIntegral p hp
    letI : IsIntegral (affineSchemeOver ℂ (B p)).left := targetIntegral p
    (gaussianWeierstrassOpenMap p).left (genericPoint (affineSchemeOver ℂ (A p)).left) =
      genericPoint (affineSchemeOver ℂ (B p)).left := by
  let : IsDomain (A p) := orderedAffineRing_isDomain p hp
  change (Spec.map (CommRingCat.ofHom (weierstrassOpenMapAlgHom p).toRingHom))
    (genericPoint (Spec (.of (A p)))) = genericPoint (Spec (.of (B p)))
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap (weierstrassOpenMapAlgHom p).toRingHom ⊥ = ⊥
  exact (RingHom.injective_iff_ker_eq_bot _).mp (weierstrassOpenMapAlgHom_injective p)

private def orderedRootDifferences : A p :=
  (sourceT p 0 - sourceT p 1) * (sourceT p 0 - sourceT p 2) * (sourceT p 1 - sourceT p 2)

private theorem nonzero_rootDifferences_iff (χ : affineComplexPoints (A p)) :
    χ (orderedRootDifferences p) ≠ 0 ↔ Function.Injective (orderedParameter (orderedPointOfCharacter p χ)) := by
  let t := orderedParameter (orderedPointOfCharacter p χ)
  simp only [orderedRootDifferences, map_mul, map_sub, ← orderedParameter_ofCharacter]
  change (t 0 - t 1) * (t 0 - t 2) * (t 1 - t 2) ≠ 0 ↔ Function.Injective t
  constructor
  · intro h i j he
    have h₁ := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h₂ := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h₃ := sub_ne_zero.mp (right_ne_zero_of_mul h)
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact (h₁ he).elim
      | exact (h₁ he.symm).elim
      | exact (h₂ he).elim
      | exact (h₂ he.symm).elim
      | exact (h₃ he).elim
      | exact (h₃ he.symm).elim
  · intro h
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h.ne (by decide : (0 : Fin 3) ≠ 1)))
      (sub_ne_zero.mpr (h.ne (by decide : (0 : Fin 3) ≠ 2))))
      (sub_ne_zero.mpr (h.ne (by decide : (1 : Fin 3) ≠ 2)))

private theorem orderedRootDifferences_ne_zero : orderedRootDifferences p ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_distinct_orderedPoint p
  obtain ⟨χ, hχ⟩ := orderedPointOfCharacter_surjective p u
  have he := (nonzero_rootDifferences_iff p χ).mpr (hχ ▸ hu)
  intro h
  exact he (by rw [h, map_zero])

private theorem distinct_complexPoint_in_open (hp : Function.Injective p)
    (U : (affineSchemeOver ℂ (A p)).left.Opens) :
    letI : IsIntegral (affineSchemeOver ℂ (A p)).left := gaussianOrderedAffine_isIntegral p hp
    genericPoint (affineSchemeOver ℂ (A p)).left ∈ U →
    ∃ x : schemeComplexPoints (affineSchemeOver ℂ (A p)),
      schemeComplexPoints.underlying x ∈ U ∧
      Function.Injective (orderedParameter (orderedPointOfCharacter p ((affineSchemePointEquiv _).symm x))) := by
  let : IsDomain (A p) := orderedAffineRing_isDomain p hp
  let : Nonempty (affineComplexPoints (A p)) := affineCharacter_nonempty p
  let : Algebra.FiniteType ℂ (A p) := source_finiteType p
  intro hU
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A p)).exists_subset_of_mem_open hU U.2
  have hr0 : r ≠ 0 := by
    intro e
    exact hr (e.symm ▸ Ideal.zero_mem _)
  have hd : r * orderedRootDifferences p ≠ 0 := mul_ne_zero hr0 (orderedRootDifferences_ne_zero p)
  obtain ⟨χ, hχ⟩ := (ComplexPoints.AffineDensity.ClosednessConstruction.dense_affine_principal_open _ hd).nonempty
  change χ (r * orderedRootDifferences p) ≠ 0 at hχ
  rw [map_mul] at hχ
  refine ⟨affineSchemePointEquiv (A p) χ, hsub ?_, ?_⟩
  · change r ∉ RingHom.ker χ.toRingHom
    exact left_ne_zero_of_mul hχ
  · rw [Equiv.symm_apply_apply]
    exact (nonzero_rootDifferences_iff p χ).mp (right_ne_zero_of_mul hχ)

open AnalyticRestriction.Construction in
private def restrictedFibreEquiv
    {X Y : Over Foundations.Scheme.ProjectiveSpace.complexBase} (f : X ⟶ Y) (V : Y.left.Opens)
    (y : schemeComplexPoints (openSchemeOver Y V)) :
    {x // schemeComplexPoints.map (restrictedSchemeMap f V) x = y} ≃
      {x // schemeComplexPoints.map f x = schemeComplexPoints.map (openSchemeInclusion Y V) y} := by
  let eX := openSchemePointHomeomorph X (f.left ⁻¹ᵁ V)
  let eY := openSchemePointHomeomorph Y V
  have he (x : schemeComplexPoints (openSchemeOver X (f.left ⁻¹ᵁ V))) :
      schemeComplexPoints.map f (eX x).val =
        (eY (schemeComplexPoints.map (restrictedSchemeMap f V) x)).val := by
    change (x ≫ openSchemeInclusion X (f.left ⁻¹ᵁ V)) ≫ f =
      (x ≫ restrictedSchemeMap f V) ≫ openSchemeInclusion Y V
    rw [Category.assoc, Category.assoc, restrictedSchemeMap_inclusion]
  let F : {x // schemeComplexPoints.map (restrictedSchemeMap f V) x = y} →
      {x // schemeComplexPoints.map f x = schemeComplexPoints.map (openSchemeInclusion Y V) y} :=
    fun x => ⟨(eX x.val).val, by rw [he, x.property]; rfl⟩
  apply Equiv.ofBijective F
  constructor
  · intro x z h
    apply Subtype.ext
    apply eX.injective
    have h' := congrArg (fun w => w.val) h
    exact Subtype.ext h'
  · intro z
    have hz : z.val ∈ (schemeAnalyticOpen X (f.left ⁻¹ᵁ V) : Set (schemeComplexPoints X)) := by
      rw [schemeAnalyticOpen_preimage, Set.mem_preimage, z.property]
      exact (eY y).property
    let x := eX.symm ⟨z.val, hz⟩
    have hx : (eX x).val = z.val := congrArg Subtype.val (eX.apply_symm_apply ⟨z.val, hz⟩)
    have hf : schemeComplexPoints.map (restrictedSchemeMap f V) x = y := by
      apply eY.injective
      apply Subtype.ext
      rw [← he, hx, z.property]
      rfl
    exact ⟨⟨x, hf⟩, Subtype.ext hx⟩

/-- The degree appearing in the proper cycle push-pull identity is the exact
generic residue degree of the branch-free Gaussian scheme morphism. -/
theorem gaussianWeierstrassOpenMap_residueDegree (hp : Function.Injective p) :
    letI : IsIntegral (affineSchemeOver ℂ (A p)).left := gaussianOrderedAffine_isIntegral p hp
    (gaussianWeierstrassOpenMap p).left.residueDegree (genericPoint (affineSchemeOver ℂ (A p)).left) =
      1536 := by
  let X := affineSchemeOver ℂ (A p)
  let Y := affineSchemeOver ℂ (B p)
  let f := gaussianWeierstrassOpenMap p
  let : IsIntegral X.left := gaussianOrderedAffine_isIntegral p hp
  let : IsIntegral Y.left := targetIntegral p
  let : IsFinite f.left := gaussianWeierstrassOpenMap_isFinite p
  let : Algebra.FiniteType ℂ (B p) := weierstrassOpenRing_finiteType p
  let : IsNoetherianRing (B p) := Algebra.FiniteType.isNoetherianRing ℂ (B p)
  let : IsLocallyNoetherian Y.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of (B p))))
  let : LocallyOfFinitePresentation f.left := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (B p))))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hη := gaussianWeierstrassOpenMap_genericPoint p hp
  have hd := source_target_dimension p hp
  rw [← f.w] at hd
  obtain ⟨V, hV, hfin, het⟩ := GenericEtale.Construction.exists_generic_finiteEtale_open
    f.left Y.hom hη hd
  let : Nonempty V := ⟨⟨genericPoint Y.left, hV⟩⟩
  have hηV : genericPoint X.left ∈ f.left ⁻¹ᵁ V := by
    change f.left (genericPoint X.left) ∈ V
    rw [hη]
    exact hV
  let : Nonempty (f.left ⁻¹ᵁ V) := ⟨⟨genericPoint X.left, hηV⟩⟩
  let : IsFinite (f.left ∣_ V) := hfin
  let : Etale (f.left ∣_ V) := het
  obtain ⟨a, ha, hdist⟩ := distinct_complexPoint_in_open p hp (f.left ⁻¹ᵁ V) hηV
  let eX := AnalyticRestriction.Construction.openSchemePointHomeomorph X (f.left ⁻¹ᵁ V)
  let a' := eX.symm ⟨a, ha⟩
  let y := schemeComplexPoints.map (AnalyticRestriction.Construction.restrictedSchemeMap f V) a'
  have hy : schemeComplexPoints.map (AnalyticRestriction.Construction.openSchemeInclusion Y V) y =
      schemeComplexPoints.map f a := by
    change (a' ≫ AnalyticRestriction.Construction.restrictedSchemeMap f V) ≫
      AnalyticRestriction.Construction.openSchemeInclusion Y V = _
    rw [Category.assoc, AnalyticRestriction.Construction.restrictedSchemeMap_inclusion, ← Category.assoc]
    have he : (eX a').val = a := congrArg Subtype.val (eX.apply_symm_apply ⟨a, ha⟩)
    exact congrArg (fun x => schemeComplexPoints.map f x) he
  have hCount := RestrictionDegree.Construction.restrictedSchemeMap_fiber_card f hη V y
  rw [Nat.card_congr (restrictedFibreEquiv f V y), hy,
    card_gaussianWeierstrassOpenMap_complexFibre p a hdist] at hCount
  exact hCount.symm

#print axioms gaussianWeierstrassOpenMap_genericPoint
#print axioms gaussianWeierstrassOpenMap_residueDegree

end

end MumfordUpstream.GaussianWeierstrassScheme
