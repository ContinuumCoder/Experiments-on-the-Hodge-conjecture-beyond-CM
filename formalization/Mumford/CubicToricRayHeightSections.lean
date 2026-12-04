import Mumford.CubicToricCechModuleCoordinates

/-! Effective toric coefficient modules determined by nonnegative
heights on the eleven rays. Their affine sections are characterized
by pairings with the rays of the face. -/

namespace Mumford.Cubic.Toric.RayHeight

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Matrix
open scoped Matrix
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

abbrev RayHeight := Fin 11 → ℕ

def heightThreshold (h : RayHeight) (p : Fin 11) : ℤ := (h p : ℤ)

def thresholdCharacter (a : Fin 29) (k : RayHeight) : LatticeCharacter :=
  chartCharacterOfPowers a (fun i => heightThreshold k ((chart a).point i))

theorem thresholdCharacter_pairing (a : Fin 29) (k : RayHeight) (p : Fin 11)
    (hp : rayInChart p a) : characterPairing (thresholdCharacter a k) p = heightThreshold k p := by
  obtain ⟨i,hi⟩ := hp
  rw [hi,← chartCharacterPowers_eq_pairing,thresholdCharacter,chartCharacterPowers_characterOfPowers]

def thresholdExponent (S : NewtonFace) (a : Fin 29) (hS : S ≤ maximalFace a) (k : RayHeight) :
    rayCharacterMonoid S :=
  ⟨thresholdCharacter a k,fun p hp => by
    rw [thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (hS hp))]
    exact Int.natCast_nonneg _⟩

def thresholdMonomial (S : NewtonFace) (a : Fin 29) (hS : S ≤ maximalFace a) (k : RayHeight) :
    NewtonFaceRing S := AddMonoidAlgebra.single (thresholdExponent S a hS k) 1

private theorem ideal_span_eq_of_equal_on_rays (S : NewtonFace) (u v : rayCharacterMonoid S)
    (h : ∀ p ∈ S.val, characterPairing u.val p = characterPairing v.val p) :
    Ideal.span ({AddMonoidAlgebra.single u (1 : ℂ)} : Set (NewtonFaceRing S)) =
      Ideal.span {AddMonoidAlgebra.single v (1 : ℂ)} := by
  have hDvd (u v : rayCharacterMonoid S) (h : ∀ p ∈ S.val,
      characterPairing v.val p ≤ characterPairing u.val p) :
      AddMonoidAlgebra.single v (1 : ℂ) ∣ AddMonoidAlgebra.single u (1 : ℂ) := by
    let d : rayCharacterMonoid S := ⟨u.val-v.val,fun p hp => by
      rw [characterPairing_sub]
      exact sub_nonneg.mpr (h p hp)⟩
    refine ⟨AddMonoidAlgebra.single d 1,?_⟩
    have he : v+d = u := Subtype.ext (add_sub_cancel _ _)
    rw [AddMonoidAlgebra.single_mul_single,he,mul_one]
  apply le_antisymm
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (hDvd u v (fun p hp => (h p hp).ge))
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (hDvd v u (fun p hp => (h p hp).le))

/-- The monomials defined in any two charts generate the same ideal on
their common ray face. -/
theorem thresholdMonomial_ideal_independent (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) (k : RayHeight) :
    Ideal.span ({thresholdMonomial S a ha k} : Set (NewtonFaceRing S)) =
      Ideal.span {thresholdMonomial S b hb k} := by
  apply ideal_span_eq_of_equal_on_rays
  intro p hp
  change characterPairing (thresholdCharacter a k) p = characterPairing (thresholdCharacter b k) p
  rw [thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp)),
      thresholdCharacter_pairing b k p ((mem_chartRaySet b p).mp (hb hp))]

def toricCoefficientIdeal (S : NewtonFace) (k : RayHeight) : Ideal (NewtonFaceRing S) :=
  Ideal.span {thresholdMonomial S S.property.choose S.property.choose_spec k}

theorem toricCoefficientIdeal_eq (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) (k : RayHeight) :
    toricCoefficientIdeal S k = Ideal.span {thresholdMonomial S a ha k} :=
  thresholdMonomial_ideal_independent S _ _ _ ha k

theorem toricCoefficientIdeal_restrict {S T : NewtonFace} (h : S ≤ T) (k : RayHeight) :
    (toricCoefficientIdeal T k).map (rayRingRestriction h) = toricCoefficientIdeal S k := by
  obtain ⟨a,ha⟩ := T.property
  rw [toricCoefficientIdeal_eq T a ha,toricCoefficientIdeal_eq S a (h.trans ha),Ideal.map_span,Set.image_singleton]
  simp only [rayRingRestriction,thresholdMonomial,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  rfl

abbrev CoefficientQuotient (S : NewtonFace) (k : RayHeight) := NewtonFaceRing S ⧸ toricCoefficientIdeal S k

def coefficientQuotientRestriction {S T : NewtonFace} (h : S ≤ T) (k : RayHeight) :
    CoefficientQuotient T k →+* CoefficientQuotient S k :=
  Ideal.quotientMap _ (rayRingRestriction h) (Ideal.map_le_iff_le_comap.mp (toricCoefficientIdeal_restrict h k).le)

theorem coefficientQuotientRestriction_away (a : Fin 29) {S T : NewtonFace} (h : S ≤ T)
    (hT : T ≤ maximalFace a) (k : RayHeight) :
    letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) := (coefficientQuotientRestriction h k).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T hT))
      (CoefficientQuotient S k) := by
  letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := (rayRingRestriction h).toAlgebra
  letI := rayRingRestriction_away a h hT
  exact quotient_away_of_map_eq _ _ _ (toricCoefficientIdeal_restrict h k)

theorem coefficientQuotientRestriction_refl (S : NewtonFace) (k : RayHeight) :
    coefficientQuotientRestriction (S := S) le_rfl k = RingHom.id _ := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp [coefficientQuotientRestriction,rayRingRestriction_refl]

theorem coefficientQuotientRestriction_comp {S T U : NewtonFace} (hS : S ≤ T) (hT : T ≤ U) (k : RayHeight) :
    (coefficientQuotientRestriction hS k).comp (coefficientQuotientRestriction hT k) =
      coefficientQuotientRestriction (hS.trans hT) k := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [RingHom.comp_apply,coefficientQuotientRestriction,Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (congrFun (congrArg DFunLike.coe (rayRingRestriction_comp hS hT)) x)

def coefficientFaceRingFunctor (k : RayHeight) : NewtonFaceᵒᵖ ⥤ CommRingCat := {
  obj S := CommRingCat.of (CoefficientQuotient S.unop k)
  map f := CommRingCat.ofHom (coefficientQuotientRestriction (leOfHom f.unop) k)
  map_id S := by rw [coefficientQuotientRestriction_refl]; rfl
  map_comp f g :=
    congrArg CommRingCat.ofHom (coefficientQuotientRestriction_comp (leOfHom g.unop) (leOfHom f.unop) k).symm
}

def coefficientFaceScheme (k : RayHeight) : NewtonFace ⥤ Scheme :=
  (coefficientFaceRingFunctor k).rightOp ⋙ Scheme.Spec

def coefficientFaceSpecMap (k : RayHeight) (S : NewtonFace) :
    (coefficientFaceScheme k).obj S ⟶ newtonFaceScheme.obj S :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k)))

theorem coefficientFaceSpecMap_natural (k : RayHeight) {S T : NewtonFace} (f : S ⟶ T) :
    (coefficientFaceScheme k).map f ≫ coefficientFaceSpecMap k T =
      coefficientFaceSpecMap k S ≫ newtonFaceScheme.map f := by
  change Spec.map (CommRingCat.ofHom (coefficientQuotientRestriction (leOfHom f) k)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal T k))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k))) ≫
      Spec.map (CommRingCat.ofHom (rayRingRestriction (leOfHom f)))
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  rfl

def coefficientFaceEmbedding (k : RayHeight) : coefficientFaceScheme k ⟶ newtonFaceScheme where
  app S := coefficientFaceSpecMap k S
  naturality _ _ f := coefficientFaceSpecMap_natural k f

instance coefficientFaceScheme_openImmersion (k : RayHeight) {S T : NewtonFace} (f : S ⟶ T) :
    IsOpenImmersion ((coefficientFaceScheme k).map f) := by
  obtain ⟨a,ha⟩ := T.property
  letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) :=
    (coefficientQuotientRestriction (leOfHom f) k).toAlgebra
  letI := coefficientQuotientRestriction_away a (leOfHom f) ha k
  exact IsOpenImmersion.of_isLocalization
    (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T ha))

theorem coefficientFaceScheme_range (a : Fin 29) (k : RayHeight) {S T : NewtonFace} (f : S ⟶ T)
    (ha : T ≤ maximalFace a) :
    Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom f) k)) =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T ha)) :
        Set (PrimeSpectrum (CoefficientQuotient T k))) := by
  letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) :=
    (coefficientQuotientRestriction (leOfHom f) k).toAlgebra
  letI := coefficientQuotientRestriction_away a (leOfHom f) ha k
  exact PrimeSpectrum.localization_away_comap_range (CoefficientQuotient S k) _

instance coefficientFaceScheme_locallyDirected (k : RayHeight) :
    (coefficientFaceScheme k ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro S T U f g x y h
  change (coefficientFaceScheme k).map f x = (coefficientFaceScheme k).map g y at h
  obtain ⟨a,ha⟩ := U.property
  let z : PrimeSpectrum (CoefficientQuotient U k) := (coefficientFaceScheme k).map f x
  have hS : z ∈ Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom f) k)) := ⟨x,rfl⟩
  have hT : z ∈ Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom g) k)) := ⟨y,h.symm⟩
  rw [coefficientFaceScheme_range a k f ha] at hS
  rw [coefficientFaceScheme_range a k g ha] at hT
  let L := faceInter S T
  let fL : L ⟶ S := homOfLE (faceInter_le_left S T)
  let gL : L ⟶ T := homOfLE (faceInter_le_right S T)
  let w := PrimeSpectrum.comap (Ideal.Quotient.mk (toricCoefficientIdeal U k)) z
  have hInter := rayFaceDenominator_inter_not_mem a S T U ha w hS hT
  have hRange : z ∈ Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom (fL ≫ f)) k)) := by
    rw [coefficientFaceScheme_range a k (fL ≫ f) ha]
    exact hInter
  obtain ⟨z',hz⟩ := hRange
  change (coefficientFaceScheme k).map (fL ≫ f) z' = z at hz
  have h' : (coefficientFaceScheme k).map (gL ≫ g) z' = z := by
    rw [Subsingleton.elim (gL ≫ g) (fL ≫ f)]
    exact hz
  rw [Functor.map_comp,Scheme.Hom.comp_apply] at hz h'
  refine ⟨L,fL,gL,z',?_,?_⟩
  · exact ((coefficientFaceScheme k).map f).isOpenEmbedding.injective hz
  · exact ((coefficientFaceScheme k).map g).isOpenEmbedding.injective (h'.trans h)

abbrev witnessCoefficientSubscheme (k : RayHeight) : Scheme := colimit (coefficientFaceScheme k)

def witnessCoefficientImmersion (k : RayHeight) : witnessCoefficientSubscheme k ⟶ witnessNewtonScheme :=
  colimit.desc (coefficientFaceScheme k)
    ⟨witnessNewtonScheme,fun S => coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S,by
      intro S T f
      change (coefficientFaceScheme k).map f ≫ coefficientFaceSpecMap k T ≫ witnessNewtonFaceOpen T =
        (coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S) ≫ 𝟙 witnessNewtonScheme
      rw [Category.comp_id,← Category.assoc,coefficientFaceSpecMap_natural,Category.assoc,witnessNewtonFaceOpen_comp]⟩

theorem witnessCoefficientImmersion_chart (k : RayHeight) (S : NewtonFace) :
    colimit.ι (coefficientFaceScheme k) S ≫ witnessCoefficientImmersion k =
      coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S :=
  colimit.ι_desc _ _

theorem coefficientFaceRestriction_range_iff (k : RayHeight) {S T : NewtonFace} (f : S ⟶ T)
    (x : (coefficientFaceScheme k).obj T) :
    x ∈ Set.range ((coefficientFaceScheme k).map f) ↔
      coefficientFaceSpecMap k T x ∈ Set.range (newtonFaceScheme.map f) := by
  obtain ⟨a,ha⟩ := T.property
  change x ∈ Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom f) k)) ↔
    PrimeSpectrum.comap (Ideal.Quotient.mk (toricCoefficientIdeal T k)) x ∈
      Set.range (PrimeSpectrum.comap (rayRingRestriction (leOfHom f)))
  rw [coefficientFaceScheme_range a k f ha,rayFaceSpec_range a (leOfHom f) ha]
  rfl

theorem witnessCoefficient_preimage_face (k : RayHeight) (S : NewtonFace) :
    Set.range (colimit.ι (coefficientFaceScheme k) S) =
      (witnessCoefficientImmersion k) ⁻¹' (Set.range (witnessNewtonFaceOpen S)) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨coefficientFaceSpecMap k S x,?_⟩
    exact (congrArg (fun f : (coefficientFaceScheme k).obj S ⟶ witnessNewtonScheme => f x)
      (witnessCoefficientImmersion_chart k S)).symm
  · rintro ⟨y,hy⟩
    obtain ⟨T,x,hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (coefficientFaceScheme k) z
    subst z
    have hy' : witnessNewtonFaceOpen S y = witnessNewtonFaceOpen T (coefficientFaceSpecMap k T x) := by
      exact hy.trans (congrArg (fun f : (coefficientFaceScheme k).obj T ⟶ witnessNewtonScheme => f x)
        (witnessCoefficientImmersion_chart k T))
    have hPair : witnessNewtonFaceOpen T (coefficientFaceSpecMap k T x) ∈
        Set.range (witnessNewtonFaceOpen S) ∩ Set.range (witnessNewtonFaceOpen T) :=
      ⟨⟨y,hy'⟩,⟨_,rfl⟩⟩
    rw [← witnessNewtonFaceOpen_inter] at hPair
    obtain ⟨w,hw⟩ := hPair
    let f : faceInter S T ⟶ T := homOfLE (faceInter_le_right S T)
    let g : faceInter S T ⟶ S := homOfLE (faceInter_le_left S T)
    have hBase : newtonFaceScheme.map f w = coefficientFaceSpecMap k T x := by
      apply (witnessNewtonFaceOpen T).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp]
      exact hw
    obtain ⟨w',hw'⟩ := (coefficientFaceRestriction_range_iff k f x).mpr ⟨w,hBase⟩
    refine ⟨(coefficientFaceScheme k).map g w',?_⟩
    rw [← Scheme.Hom.comp_apply,colimit.w,← colimit.w (coefficientFaceScheme k) f,Scheme.Hom.comp_apply,hw']

theorem witnessCoefficient_pullback_first_range (k : RayHeight) (S : NewtonFace) :
    Set.range (colimit.ι (coefficientFaceScheme k) S) =
      Set.range (pullback.fst (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S)) := by
  rw [witnessCoefficient_preimage_face,IsOpenImmersion.range_pullbackFst]
  rfl

def witnessCoefficient_pullback_iso (k : RayHeight) (S : NewtonFace) :
    (coefficientFaceScheme k).obj S ≅ pullback (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S) :=
  IsOpenImmersion.isoOfRangeEq (colimit.ι (coefficientFaceScheme k) S)
    (pullback.fst (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S))
    (witnessCoefficient_pullback_first_range k S)

theorem witnessCoefficient_pullback_snd (k : RayHeight) (S : NewtonFace) :
    (witnessCoefficient_pullback_iso k S).hom ≫
      pullback.snd (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S) =
        coefficientFaceSpecMap k S := by
  apply (cancel_mono (witnessNewtonFaceOpen S)).mp
  rw [Category.assoc,← pullback.condition,← Category.assoc,
    witnessCoefficient_pullback_iso,IsOpenImmersion.isoOfRangeEq_hom_fac,witnessCoefficientImmersion_chart]

instance coefficientFaceSpecMap_closedImmersion (k : RayHeight) (S : NewtonFace) :
    IsClosedImmersion (coefficientFaceSpecMap k S) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance witnessCoefficient_closedImmersion (k : RayHeight) :
    IsClosedImmersion (witnessCoefficientImmersion k) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) witnessNewtonMaximalCover).mpr
  intro a
  change IsClosedImmersion (pullback.snd (witnessCoefficientImmersion k) (witnessNewtonFaceOpen (maximalFace a)))
  rw [← (Iso.inv_comp_eq (witnessCoefficient_pullback_iso k (maximalFace a))).mpr
    (witnessCoefficient_pullback_snd k (maximalFace a)).symm]
  infer_instance

abbrev openCoefficientFace (k : RayHeight) (S : NewtonFace) : (witnessCoefficientSubscheme k).Opens :=
  (colimit.ι (coefficientFaceScheme k) S).opensRange

theorem preimage_openFace (k : RayHeight) (S : NewtonFace) :
    (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S = openCoefficientFace k S := by
  apply TopologicalSpace.Opens.ext
  exact (witnessCoefficient_preimage_face k S).symm

private theorem openImmersion_preimage_range_top {X Y : Scheme}
    (f : X ⟶ Y) [IsOpenImmersion f] : f ⁻¹ᵁ f.opensRange = ⊤ := by
  rw [← f.image_top_eq_opensRange,f.preimage_image_eq]

private theorem ΓIsoTop_inv_appLE {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] :
    (IsOpenImmersion.ΓIsoTop f).inv =
      f.appLE f.opensRange ⊤ (openImmersion_preimage_range_top f).ge := by
  simp only [IsOpenImmersion.ΓIsoTop,Iso.trans_inv,Functor.mapIso_inv,Iso.symm_inv,
    Scheme.Hom.appIso_hom',Iso.op_inv,eqToIso.inv,eqToHom_op,Scheme.Hom.map_appLE]

private def coefficientFaceAppLE (k : RayHeight) (S : NewtonFace) :
    Γ(witnessCoefficientSubscheme k, (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⟶
      Γ((coefficientFaceScheme k).obj S, ⊤) :=
  (colimit.ι (coefficientFaceScheme k) S).appLE ((witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⊤
    (by rw [preimage_openFace]; exact (openImmersion_preimage_range_top _).ge)

private instance coefficient_face_appLE_iso (k : RayHeight) (S : NewtonFace) :
    IsIso (coefficientFaceAppLE k S) := by
  let f := colimit.ι (coefficientFaceScheme k) S
  let U := (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S
  have hIso (V : (witnessCoefficientSubscheme k).Opens) (hV : V = f.opensRange)
      (h : (⊤ : ((coefficientFaceScheme k).obj S).Opens) ≤ f ⁻¹ᵁ V) : IsIso (f.appLE V ⊤ h) := by
    subst V
    rw [← ΓIsoTop_inv_appLE]
    infer_instance
  exact hIso U (preimage_openFace k S) _

def coefficientFaceSectionRingIso (k : RayHeight) (S : NewtonFace) :
    Γ(witnessCoefficientSubscheme k, (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ≅
      CommRingCat.of (CoefficientQuotient S k) :=
  asIso (coefficientFaceAppLE k S) ≪≫ Scheme.ΓSpecIso _

theorem coefficientFaceSectionRingIso_hom (k : RayHeight) (S : NewtonFace) :
    (coefficientFaceSectionRingIso k S).hom =
      (colimit.ι (coefficientFaceScheme k) S).appLE ((witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⊤
        (by rw [preimage_openFace]; exact (openImmersion_preimage_range_top _).ge) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (CoefficientQuotient S k))).hom := by
  rfl

theorem coefficientFaceSectionRingIso_quotient (k : RayHeight) (S : NewtonFace) :
    (witnessCoefficientImmersion k).app (openFace S) ≫ (coefficientFaceSectionRingIso k S).hom =
      (faceSectionRingIso S).hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k)) := by
  rw [coefficientFaceSectionRingIso_hom,faceSectionRingIso_hom,← Category.assoc,
    ← Scheme.Hom.comp_appLE,Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  change _ = ((witnessNewtonFaceOpen S).appLE _ ⊤ _ ≫ (coefficientFaceSpecMap k S).appTop) ≫ _
  rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  simp only [witnessCoefficientImmersion_chart]
  rfl

def laurentThresholdSupports (S : NewtonFace) (k : RayHeight) (P : LaurentRing) : Prop :=
  ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, heightThreshold k p ≤ characterPairing u p

private theorem rayRingToLaurent_support (S : NewtonFace) (Q : NewtonFaceRing S) :
    ∀ u ∈ (rayRingToLaurent S Q).coeff.support, ∀ p ∈ S.val, 0 ≤ characterPairing u p := by
  classical
  intro u hu p hp
  change u ∈ (Finsupp.mapDomain Subtype.val Q.coeff).support at hu
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  rw [← he]
  exact v.property p hp

theorem rayRingToLaurent_coeffIdeal_support (S : NewtonFace) (k : RayHeight) (Q : NewtonFaceRing S)
    (hQ : Q ∈ toricCoefficientIdeal S k) : laurentThresholdSupports S k (rayRingToLaurent S Q) := by
  classical
  obtain ⟨a,ha⟩ := S.property
  rw [toricCoefficientIdeal_eq S a ha k,Ideal.mem_span_singleton] at hQ
  obtain ⟨R,rfl⟩ := hQ
  intro u hu p hp
  have hTerm : rayRingToLaurent S (thresholdMonomial S a ha k) =
      AddMonoidAlgebra.single (thresholdCharacter a k) 1 := by
    simp [rayRingToLaurent,thresholdMonomial,canonicalCharacterInclusion,thresholdExponent]
  rw [map_mul,hTerm] at hu
  obtain ⟨v,hv,huv⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset (rayRingToLaurent S R) 1 (thresholdCharacter a k) hu)
  rw [← huv,characterPairing_add,
    thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp))]
  exact le_add_of_nonneg_right (rayRingToLaurent_support S R v hv p hp)

theorem exists_coeffIdeal_of_laurent_support (S : NewtonFace) (k : RayHeight) (P : LaurentRing)
    (hP : laurentThresholdSupports S k P) :
    ∃ Q ∈ toricCoefficientIdeal S k, rayRingToLaurent S Q = P := by
  classical
  obtain ⟨a,ha⟩ := S.property
  let t := thresholdCharacter a k
  let R : LaurentRing := AddMonoidAlgebra.single (-t) 1 * P
  have hSR : (R.coeff.support : Set LatticeCharacter) ⊆ Set.range (canonicalCharacterInclusion S) := by
    intro u hu
    have hR : u ∈ R.coeff.support := hu
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset P 1 (-t) hR)
    refine ⟨⟨u,fun p hp => ?_⟩,rfl⟩
    rw [← he,characterPairing_add,characterPairing_neg,
      thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp))]
    have hh := hP v hv p hp
    omega
  let B : NewtonFaceRing S := AddMonoidAlgebra.comapDomain (canonicalCharacterInclusion S)
    Subtype.val_injective R
  have hB : rayRingToLaurent S B = R := AddMonoidAlgebra.mapDomain_comapDomain hSR _
  let E := thresholdMonomial S a ha k
  refine ⟨E*B,?_ ,?_⟩
  · rw [toricCoefficientIdeal_eq S a ha k,Ideal.mem_span_singleton]
    exact dvd_mul_right E B
  · have hE : rayRingToLaurent S E = AddMonoidAlgebra.single t 1 := by
      simp [E,t,rayRingToLaurent,thresholdMonomial,canonicalCharacterInclusion,thresholdExponent]
    rw [map_mul,hB,hE,← mul_assoc,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
    change (1 : LaurentRing) * P = P
    exact one_mul P

def witnessToricCoefficientModule (k : RayHeight) : witnessNewtonScheme.Modules :=
  SchemeIdealModule.BundleCycles.schemeIdealModule (witnessCoefficientImmersion k)

instance (k : RayHeight) : (witnessToricCoefficientModule k).IsQuasicoherent := by
  dsimp [witnessToricCoefficientModule,SchemeIdealModule.BundleCycles.schemeIdealModule]
  let X := witnessNewtonScheme
  let Z := witnessCoefficientSubscheme k
  let O := OAI.AlgebraicGeometry.DivisorClass.Chern.Line.Bundles.Construction.structureModule
  letI : (O X).IsQuasicoherent := (Line.Bundles.LineBundle.trivial X).isQuasicoherent
  letI : (O Z).IsQuasicoherent := (Line.Bundles.LineBundle.trivial Z).isQuasicoherent
  letI := Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent
    (witnessCoefficientImmersion k) (O Z)
  exact Quasicoherent.Kernels.module_quasicoherent_kernel _

theorem coefficientFaceRing_kernel (k : RayHeight) (S : NewtonFace) (x : Γ(witnessNewtonScheme, openFace S)) :
    x ∈ RingHom.ker ((witnessCoefficientImmersion k).app (openFace S)).hom ↔
      (faceSectionRingIso S).hom x ∈ toricCoefficientIdeal S k := by
  rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
  have h := ConcreteCategory.congr_hom (coefficientFaceSectionRingIso_quotient k S) x
  change (coefficientFaceSectionRingIso k S).hom ((witnessCoefficientImmersion k).app (openFace S) x) =
    (Ideal.Quotient.mk (toricCoefficientIdeal S k)) ((faceSectionRingIso S).hom x) at h
  rw [← h]
  exact ⟨fun he => by rw [he,map_zero],fun he =>
    (ConcreteCategory.bijective_of_isIso (coefficientFaceSectionRingIso k S).hom).1 (he.trans (map_zero _).symm)⟩

def toricCoefficientSectionExpansion (k : RayHeight) (S : NewtonFace) :
    Γ(witnessToricCoefficientModule k, openFace S) →+ (LatticeCharacter →₀ ℂ) where
  toFun x := (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear (witnessCoefficientImmersion k) (openFace S) x))).coeff
  map_zero' := by simp
  map_add' x y := by simp

theorem toricCoefficientSectionExpansion_injective (k : RayHeight) (S : NewtonFace) :
    Function.Injective (toricCoefficientSectionExpansion k S) :=
  AddMonoidAlgebra.coeff_injective.comp ((rayRingToLaurent_injective S).comp
    ((ConcreteCategory.bijective_of_isIso (faceSectionRingIso S).hom).1.comp
      (schemeIdealModuleSectionLinear_injective (witnessCoefficientImmersion k) (openFace S))))

def coefficientSupportsFace (k : RayHeight) (S : NewtonFace) (g : LatticeCharacter →₀ ℂ) : Prop :=
  ∀ u ∈ g.support, ∀ p ∈ S.val, heightThreshold k p ≤ characterPairing u p

theorem toricCoefficientSectionExpansion_support (k : RayHeight) (S : NewtonFace)
    (x : Γ(witnessToricCoefficientModule k, openFace S)) :
    coefficientSupportsFace k S (toricCoefficientSectionExpansion k S x) := by
  apply rayRingToLaurent_coeffIdeal_support
  exact (coefficientFaceRing_kernel k S _).mp
    (schemeIdealModuleSectionLinear_mem (witnessCoefficientImmersion k) (openFace S) x)

theorem exists_toricCoefficientSectionExpansion (k : RayHeight) (S : NewtonFace) (g : LatticeCharacter →₀ ℂ)
    (hg : coefficientSupportsFace k S g) :
    ∃ x : Γ(witnessToricCoefficientModule k, openFace S), toricCoefficientSectionExpansion k S x = g := by
  obtain ⟨Q,hQ,he⟩ := exists_coeffIdeal_of_laurent_support S k (AddMonoidAlgebra.ofCoeff g) hg
  let x := (faceSectionRingIso S).inv Q
  have hIso : (faceSectionRingIso S).hom x = Q :=
    ConcreteCategory.congr_hom (faceSectionRingIso S).inv_hom_id Q
  have hx := (coefficientFaceRing_kernel k S x).mpr (hIso.symm ▸ hQ)
  let s := (schemeIdealModuleSectionsIso (witnessCoefficientImmersion k) (openFace S)).inv ⟨x,hx⟩
  refine ⟨s,?_⟩
  change (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear (witnessCoefficientImmersion k) (openFace S) s))).coeff = g
  rw [schemeIdealModuleSectionLinear_apply,schemeIdealModuleSectionsIso_inv_apply]
  change (rayRingToLaurent S ((faceSectionRingIso S).hom x)).coeff = g
  rw [hIso,he]

theorem toricCoefficientSectionExpansion_restrict (k : RayHeight) {S T : NewtonFace} (h : S ≤ T)
    (x : Γ(witnessToricCoefficientModule k, openFace T)) :
    toricCoefficientSectionExpansion k S
      ((witnessToricCoefficientModule k).presheaf.map (homOfLE (openFace_le h)).op x) =
      toricCoefficientSectionExpansion k T x := by
  let φ := witnessCoefficientImmersion k
  let m := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion φ
  change (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear φ (openFace S) ((witnessToricCoefficientModule k).presheaf.map
      (homOfLE (openFace_le h)).op x)))).coeff =
    (rayRingToLaurent T ((faceSectionRingIso T).hom (schemeIdealModuleSectionLinear φ (openFace T) x))).coeff
  rw [schemeIdealModuleSectionLinear_apply,schemeIdealModuleSectionLinear_apply]
  erw [schemeIdealModuleInclusion_restrict φ (openFace_le h) x]
  have he := ConcreteCategory.congr_hom (faceSectionRingIso_restrict h) (m.app (openFace T) x)
  change (faceSectionRingIso S).hom (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op
      (m.app (openFace T) x)) = (rayRingRestriction h) ((faceSectionRingIso T).hom (m.app (openFace T) x)) at he
  rw [he,← RingHom.comp_apply,rayRingToLaurent_restrict]

abbrev coefficientPresheaf (k : RayHeight) :=
  ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (witnessToricCoefficientModule k)).obj

private theorem cechIntersection_eq_openFace (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection witnessNewtonMaximalOpens f = openFace (tupleFace n f) :=
  witnessNewtonTuples_opens n f

def coefficientTupleTransport (k : RayHeight) (n : ℕ)
    (f : Fin (n+1) → Fin 29) :
    (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)) ≅
      (coefficientPresheaf k).obj (op (openFace (tupleFace n f))) :=
  (coefficientPresheaf k).mapIso (eqToIso (congrArg op (cechIntersection_eq_openFace n f)))

def coefficientTupleExpansion (k : RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)) →+ (LatticeCharacter →₀ ℂ) :=
  (toricCoefficientSectionExpansion k (tupleFace n f)).comp (coefficientTupleTransport k n f).hom.hom

theorem coefficientTupleExpansion_injective (k : RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    Function.Injective (coefficientTupleExpansion k n f) :=
  (toricCoefficientSectionExpansion_injective k (tupleFace n f)).comp
    (ConcreteCategory.bijective_of_isIso (coefficientTupleTransport k n f).hom).1

theorem coefficientTupleExpansion_support (k : RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29)
    (x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f))) :
    coefficientSupportsFace k (tupleFace n f) (coefficientTupleExpansion k n f x) :=
  toricCoefficientSectionExpansion_support k (tupleFace n f) ((coefficientTupleTransport k n f).hom x)

theorem exists_coefficientTupleExpansion (k : RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29)
    (g : LatticeCharacter →₀ ℂ) (hg : coefficientSupportsFace k (tupleFace n f) g) :
    ∃ x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)),
      coefficientTupleExpansion k n f x = g := by
  obtain ⟨x,hx⟩ := exists_toricCoefficientSectionExpansion k (tupleFace n f) g hg
  refine ⟨(coefficientTupleTransport k n f).inv x,?_⟩
  have h := ConcreteCategory.congr_hom (coefficientTupleTransport k n f).inv_hom_id x
  change (toricCoefficientSectionExpansion k (tupleFace n f))
    ((coefficientTupleTransport k n f).hom ((coefficientTupleTransport k n f).inv x)) = g
  exact (congrArg _ h).trans hx

theorem coefficientTupleExpansion_face (k : RayHeight) (n : ℕ) (f : Fin (n+2) → Fin 29) (j : Fin (n+2))
    (x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens (f ∘ j.succAbove)))) :
    coefficientTupleExpansion k (n+1) f
      ((coefficientPresheaf k).map (homOfLE (cechIntersection_le_precomp witnessNewtonMaximalOpens f j.succAbove)).op x) =
        coefficientTupleExpansion k n (f ∘ j.succAbove) x := by
  let F := coefficientPresheaf k
  let S := tupleFace (n+1) f
  let T := tupleFace n (f ∘ j.succAbove)
  let h := tupleFace_delete_le n f j
  let γ := eqToHom (congrArg op (cechIntersection_eq_openFace n (f ∘ j.succAbove)))
  let δ := eqToHom (congrArg op (cechIntersection_eq_openFace (n+1) f))
  let α := (homOfLE (cechIntersection_le_precomp witnessNewtonMaximalOpens f j.succAbove)).op
  let β := (homOfLE (openFace_le h)).op
  have he : F.map α ≫ F.map δ = F.map γ ≫ F.map β := by
    rw [← F.map_comp,← F.map_comp]
    congr 1
  change toricCoefficientSectionExpansion k S ((F.map δ) ((F.map α) x)) =
    toricCoefficientSectionExpansion k T ((F.map γ) x)
  rw [show (F.map δ) ((F.map α) x) = (F.map β) ((F.map γ) x) from ConcreteCategory.congr_hom he x]
  exact toricCoefficientSectionExpansion_restrict k h ((F.map γ) x)

theorem coefficientTupleExpansion_delta (k : RayHeight) (n : ℕ)
    (c : AbelianCechCochain (coefficientPresheaf k) witnessNewtonMaximalOpens n)
    (f : Fin (n+2) → Fin 29) :
    coefficientTupleExpansion k (n+1) f (abelianCechDelta _ _ n c f) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • coefficientTupleExpansion k n (f ∘ j.succAbove) (c (f ∘ j.succAbove)) := by
  rw [abelianCechDelta,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,coefficientTupleExpansion_face]

#print axioms coefficientTupleExpansion_delta
#print axioms exists_toricCoefficientSectionExpansion

end
end Mumford.Cubic.Toric.RayHeight
