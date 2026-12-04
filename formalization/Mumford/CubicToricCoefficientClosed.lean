import Mumford.CubicToricCoefficientScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Each glued coefficient subscheme restricts to the indicated
quotient spectrum on every affine face. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option maxHeartbeats 7900000
set_option backward.isDefEq.respectTransparency false

theorem coefficientFaceRestriction_range_iff (k : Fin 5) {S T : NewtonFace} (f : S ⟶ T)
    (x : (coefficientFaceScheme k).obj T) :
    x ∈ Set.range ((coefficientFaceScheme k).map f) ↔
      coefficientFaceSpecMap k T x ∈ Set.range (newtonFaceScheme.map f) := by
  obtain ⟨a,ha⟩ := T.property
  change x ∈ Set.range (PrimeSpectrum.comap (coefficientQuotientRestriction (leOfHom f) k)) ↔
    PrimeSpectrum.comap (Ideal.Quotient.mk (toricCoefficientIdeal T k)) x ∈
      Set.range (PrimeSpectrum.comap (rayRingRestriction (leOfHom f)))
  rw [coefficientFaceScheme_range a k f ha,rayFaceSpec_range a (leOfHom f) ha]
  rfl

theorem witnessCoefficient_preimage_face (k : Fin 5) (S : NewtonFace) :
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

theorem witnessCoefficient_pullback_first_range (k : Fin 5) (S : NewtonFace) :
    Set.range (colimit.ι (coefficientFaceScheme k) S) =
      Set.range (pullback.fst (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S)) := by
  rw [witnessCoefficient_preimage_face,IsOpenImmersion.range_pullbackFst]
  rfl

def witnessCoefficient_pullback_iso (k : Fin 5) (S : NewtonFace) :
    (coefficientFaceScheme k).obj S ≅ pullback (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S) :=
  IsOpenImmersion.isoOfRangeEq (colimit.ι (coefficientFaceScheme k) S)
    (pullback.fst (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S))
    (witnessCoefficient_pullback_first_range k S)

theorem witnessCoefficient_pullback_snd (k : Fin 5) (S : NewtonFace) :
    (witnessCoefficient_pullback_iso k S).hom ≫
      pullback.snd (witnessCoefficientImmersion k) (witnessNewtonFaceOpen S) =
        coefficientFaceSpecMap k S := by
  apply (cancel_mono (witnessNewtonFaceOpen S)).mp
  rw [Category.assoc,← pullback.condition,← Category.assoc,
    witnessCoefficient_pullback_iso,IsOpenImmersion.isoOfRangeEq_hom_fac,witnessCoefficientImmersion_chart]

instance coefficientFaceSpecMap_closedImmersion (k : Fin 5) (S : NewtonFace) :
    IsClosedImmersion (coefficientFaceSpecMap k S) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance witnessCoefficient_closedImmersion (k : Fin 5) :
    IsClosedImmersion (witnessCoefficientImmersion k) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) witnessNewtonMaximalCover).mpr
  intro a
  change IsClosedImmersion (pullback.snd (witnessCoefficientImmersion k) (witnessNewtonFaceOpen (maximalFace a)))
  rw [← (Iso.inv_comp_eq (witnessCoefficient_pullback_iso k (maximalFace a))).mpr
    (witnessCoefficient_pullback_snd k (maximalFace a)).symm]
  infer_instance

#print axioms witnessCoefficient_pullback_snd
#print axioms witnessCoefficient_closedImmersion

end
end Mumford.Cubic.Toric
