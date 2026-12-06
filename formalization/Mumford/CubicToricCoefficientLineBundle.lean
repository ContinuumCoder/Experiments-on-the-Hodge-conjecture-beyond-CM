import Mumford.CubicToricBlowupProper
import Mumford.CubicToricRayHeightSections
import OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

/-! Each ray-height coefficient sheaf is the actual invertible ideal
of the regular principal equations on the Newton affine cover. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section
set_option maxHeartbeats 6800000
set_option backward.isDefEq.respectTransparency false

private theorem thresholdMonomial_isRegular (k : RayHeight.RayHeight)
    (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    IsRegular (RayHeight.thresholdMonomial S a ha k) := by
  let u := RayHeight.thresholdCharacter a k
  let e := RayHeight.thresholdMonomial S a ha k
  have he : rayRingToLaurent S e = AddMonoidAlgebra.single u 1 := by
    simp [e,u,rayRingToLaurent,RayHeight.thresholdMonomial,
      canonicalCharacterInclusion,RayHeight.thresholdExponent]
  have hUnit : IsUnit (rayRingToLaurent S e) := by
    rw [he]
    refine ⟨⟨AddMonoidAlgebra.single u 1,AddMonoidAlgebra.single (-u) 1,?_,?_⟩,rfl⟩
    · simp [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
    · simp [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  constructor
  · intro x y h
    apply rayRingToLaurent_injective S
    apply hUnit.isRegular.left
    simpa only [map_mul] using congrArg (rayRingToLaurent S) h
  · intro x y h
    apply rayRingToLaurent_injective S
    apply hUnit.isRegular.right
    simpa only [map_mul] using congrArg (rayRingToLaurent S) h

theorem coefficientFace_regularPrincipal (k : RayHeight.RayHeight) (S : NewtonFace) :
    ∃ t : Γ(witnessNewtonScheme,openFace S),
      IsRegular t ∧ RingHom.ker ((RayHeight.witnessCoefficientImmersion k).app (openFace S)).hom =
        Ideal.span {t} := by
  obtain ⟨a,ha⟩ := S.property
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  let m := RayHeight.thresholdMonomial S a ha k
  refine ⟨e.symm m,RegularRingEquiv.BundleCycles.regular_ringEquiv e.symm m
    (thresholdMonomial_isRegular k S a ha),?_⟩
  ext x
  rw [RayHeight.coefficientFaceRing_kernel,RayHeight.toricCoefficientIdeal_eq S a ha k,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  change m ∣ e x ↔ e.symm m ∣ x
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e.symm y,by rw [← map_mul,← hy,e.symm_apply_apply]⟩
  · rintro ⟨y,hy⟩
    exact ⟨e y,by rw [hy,map_mul,e.apply_symm_apply]⟩

def coefficientFaceFrame (k : RayHeight.RayHeight) (S : NewtonFace) :
    (Scheme.Modules.pullback (openFace S).ι).obj (RayHeight.witnessToricCoefficientModule k) ≅
      Line.Bundles.structureModule (openFace S).toScheme := by
  let h := coefficientFace_regularPrincipal k S
  let t := h.choose
  let U : witnessNewtonScheme.affineOpens := ⟨openFace S,isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩
  exact ((Scheme.Modules.restrictFunctorIsoPullback U.1.ι).app _).symm ≪≫
    Affine.OpenPrincipalIdealModule.BundleCycles.affineOpenPrincipalIdealModuleIso
      (RayHeight.witnessCoefficientImmersion k) U t h.choose_spec.2 h.choose_spec.1

def coefficientLineBundle (k : RayHeight.RayHeight) : Line.Bundles.LineBundle witnessNewtonScheme where
  sheaf := RayHeight.witnessToricCoefficientModule k
  locallyTrivial x := by
    obtain ⟨a,y,rfl⟩ := witnessNewtonMaximalCover.exists_eq x
    refine ⟨openFace (maximalFace a),⟨y,rfl⟩,⟨coefficientFaceFrame k (maximalFace a)⟩⟩

instance witnessNewtonScheme_isSeparated : witnessNewtonScheme.IsSeparated where
  isSeparated_terminal_from := by
    letI : IsAffine ambientNewtonSpace := inferInstanceAs (IsAffine (Spec (CommRingCat.of NewtonAmbientRing)))
    rw [← terminal.comp_from witnessNewtonToAmbient]
    infer_instance

#print axioms coefficientFaceFrame
#print axioms coefficientLineBundle

end
end Mumford.Cubic.Toric
