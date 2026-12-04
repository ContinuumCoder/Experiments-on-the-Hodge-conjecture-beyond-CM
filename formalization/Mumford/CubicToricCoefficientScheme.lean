import Mumford.CubicToricQuotientLocalization

/-! The quotients by the local coefficient ideals form an actual
glued scheme over the Newton scheme. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem coefficientQuotientRestriction_refl (S : NewtonFace) (k : Fin 5) :
    coefficientQuotientRestriction (S := S) le_rfl k = RingHom.id _ := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp [coefficientQuotientRestriction,rayRingRestriction_refl]

theorem coefficientQuotientRestriction_comp {S T U : NewtonFace} (hS : S ≤ T) (hT : T ≤ U) (k : Fin 5) :
    (coefficientQuotientRestriction hS k).comp (coefficientQuotientRestriction hT k) =
      coefficientQuotientRestriction (hS.trans hT) k := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [RingHom.comp_apply,coefficientQuotientRestriction,Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (congrFun (congrArg DFunLike.coe (rayRingRestriction_comp hS hT)) x)

def coefficientFaceRingFunctor (k : Fin 5) : NewtonFaceᵒᵖ ⥤ CommRingCat := {
  obj S := CommRingCat.of (CoefficientQuotient S.unop k)
  map f := CommRingCat.ofHom (coefficientQuotientRestriction (leOfHom f.unop) k)
  map_id S := by rw [coefficientQuotientRestriction_refl]; rfl
  map_comp f g :=
    congrArg CommRingCat.ofHom (coefficientQuotientRestriction_comp (leOfHom g.unop) (leOfHom f.unop) k).symm
}

def coefficientFaceScheme (k : Fin 5) : NewtonFace ⥤ Scheme :=
  (coefficientFaceRingFunctor k).rightOp ⋙ Scheme.Spec

def coefficientFaceSpecMap (k : Fin 5) (S : NewtonFace) :
    (coefficientFaceScheme k).obj S ⟶ newtonFaceScheme.obj S :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k)))

theorem coefficientFaceSpecMap_natural (k : Fin 5) {S T : NewtonFace} (f : S ⟶ T) :
    (coefficientFaceScheme k).map f ≫ coefficientFaceSpecMap k T =
      coefficientFaceSpecMap k S ≫ newtonFaceScheme.map f := by
  change Spec.map (CommRingCat.ofHom (coefficientQuotientRestriction (leOfHom f) k)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal T k))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k))) ≫
      Spec.map (CommRingCat.ofHom (rayRingRestriction (leOfHom f)))
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  rfl

def coefficientFaceEmbedding (k : Fin 5) : coefficientFaceScheme k ⟶ newtonFaceScheme where
  app S := coefficientFaceSpecMap k S
  naturality _ _ f := coefficientFaceSpecMap_natural k f

instance coefficientFaceScheme_openImmersion (k : Fin 5) {S T : NewtonFace} (f : S ⟶ T) :
    IsOpenImmersion ((coefficientFaceScheme k).map f) := by
  obtain ⟨a,ha⟩ := T.property
  letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) :=
    (coefficientQuotientRestriction (leOfHom f) k).toAlgebra
  letI := coefficientQuotientRestriction_away a (leOfHom f) ha k
  exact IsOpenImmersion.of_isLocalization
    (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T ha))

theorem coefficientFaceScheme_range (a : Fin 29) (k : Fin 5) {S T : NewtonFace} (f : S ⟶ T)
    (ha : T ≤ maximalFace a) :
    Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom f) k)) =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T ha)) :
        Set (PrimeSpectrum (CoefficientQuotient T k))) := by
  letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) :=
    (coefficientQuotientRestriction (leOfHom f) k).toAlgebra
  letI := coefficientQuotientRestriction_away a (leOfHom f) ha k
  exact PrimeSpectrum.localization_away_comap_range (CoefficientQuotient S k) _

instance coefficientFaceScheme_locallyDirected (k : Fin 5) :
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

abbrev witnessCoefficientSubscheme (k : Fin 5) : Scheme := colimit (coefficientFaceScheme k)

def witnessCoefficientImmersion (k : Fin 5) : witnessCoefficientSubscheme k ⟶ witnessNewtonScheme :=
  colimit.desc (coefficientFaceScheme k)
    ⟨witnessNewtonScheme,fun S => coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S,by
      intro S T f
      change (coefficientFaceScheme k).map f ≫ coefficientFaceSpecMap k T ≫ witnessNewtonFaceOpen T =
        (coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S) ≫ 𝟙 witnessNewtonScheme
      rw [Category.comp_id,← Category.assoc,coefficientFaceSpecMap_natural,Category.assoc,witnessNewtonFaceOpen_comp]⟩

theorem witnessCoefficientImmersion_chart (k : Fin 5) (S : NewtonFace) :
    colimit.ι (coefficientFaceScheme k) S ≫ witnessCoefficientImmersion k =
      coefficientFaceSpecMap k S ≫ witnessNewtonFaceOpen S :=
  colimit.ι_desc _ _

#print axioms witnessCoefficientImmersion_chart

end
end Mumford.Cubic.Toric
