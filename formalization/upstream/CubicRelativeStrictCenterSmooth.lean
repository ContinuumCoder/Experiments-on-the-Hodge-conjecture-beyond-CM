import MumfordUpstream.CubicRelativeStrictNewtonLocal
import MumfordUpstream.CubicRelativeNewtonSmoothPoint
import MumfordUpstream.CubicRelativeCommonModificationPoint
import MumfordUpstream.CubicComplexAmbientFibre
import MumfordUpstream.CubicRelativeCommonBoundary
import MumfordUpstream.EtaleClosedPullbackSmoothLocus

/-! The strict divisor is relatively smooth at complex points above either corrected center. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open MumfordUpstream.CubicAmbientTopology
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R] [IsNoetherianRing R]
private abbrev P := RelativeNewtonCoordinates R
private abbrev sMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
private abbrev sπ := sMap (C : R →+* P (R := R))

variable (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
variable (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
variable (A : CubicCoefficients R) (C₀ : RelativeClosedCubic A)

private abbrev M := cubicRelativeCorrectedModification e p he D hD
private abbrev inc := strictTransformInclusion (M e p he D hD).toBase C₀.inclusion (M e p he D hD).outside
private abbrev X := strictTransformScheme (M e p he D hD).toBase C₀.inclusion (M e p he D hD).outside
private abbrev mπ := (M e p he D hD).toBase ≫ cubicRelativeAmbientProjection R

def relativeCubicStrictStructure : X e p he D hD A C₀ ⟶ Spec (CommRingCat.of R) :=
  inc e p he D hD A C₀ ≫ mπ e p he D hD

def relativeCubicStrictRegularOpen : (X e p he D hD A C₀).Opens :=
  inc e p he D hD A C₀ ⁻¹ᵁ ((M e p he D hD).toBase ⁻¹ᵁ (M e p he D hD).outside)

instance : LocallyOfFiniteType (relativeCubicStrictStructure e p he D hD A C₀) := by
  let m := M e p he D hD
  let : IsProper m.toBase := cubicRelativeCorrectedModification_proper e p he D hD
  change LocallyOfFiniteType (strictTransformInclusion m.toBase C₀.inclusion m.outside ≫
    m.toBase ≫ cubicRelativeAmbientProjection R)
  infer_instance

instance : LocallyOfFinitePresentation (relativeCubicStrictStructure e p he D hD A C₀) :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

private theorem smoothLocus_congr {X Y : Scheme.{0}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

/-- At each point over a marked section, the actual compact strict divisor
and its regular open have the same relative étale chart as the toric pair. -/
theorem exists_relativeCubicStrictCenterChart (F : MvPolynomial NewtonVariable R) (j₀ : Fin 2)
    {B : Type} [CommRing B] {W : Scheme.{0}}
    (f g : P (R := R) →+* B) (π : W ⟶ Spec (CommRingCat.of B))
    (a : W ⟶ (M e p he D hD).globalModel) (b : W ⟶ cubicRelativeToricScheme R)
    [Etale a] [Etale b]
    (ha : IsPullback a π (M e p he D hD).toBase (sMap g ≫ cubicRelativeFiniteAffineEmbedding R))
    (hb : b ≫ relativeToricToAffine R = π ≫ sMap f)
    (hScalar : f.comp (MvPolynomial.C : R →+* P (R := R)) = g.comp MvPolynomial.C)
    (hCenter : (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map g = (relativeAmpleMonomialIdeal R).map f)
    (hP : g (relativeFiniteDivisorEquation A) = f (rename variableIndex F))
    (hStrict : ∀ k : Fin 29, (hypersurfaceOpenInAmbient (relativeToricMap k F) (relativeExceptionalBoundaryEquation (A := R) k)).ker =
      (hypersurfaceInAmbient (relativeStrictPolynomial k F)).ker)
    (point : B →+* R) (hp₀ : point.comp f = eval (0 : Fin 5 → R)) (hp₁ : point.comp g = eval (p j₀))
    (η : R →+* ℂ)
    (x : Spec (.of ℂ) ⟶ X e p he D hD A C₀)
    (hx : (x ≫ inc e p he D hD A C₀) ≫ (M e p he D hD).toBase =
      sMap η ≫ sMap (eval (p j₀)) ≫ cubicRelativeFiniteAffineEmbedding R) :
    ∃ (k : Fin 29) (Y : Scheme.{0}) (u : Y ⟶ X e p he D hD A C₀)
      (v : Y ⟶ Spec (.of (hypersurfaceRing (relativeStrictPolynomial k F))))
      (y : Spec (.of ℂ) ⟶ Y) (χ : hypersurfaceRing (relativeStrictPolynomial k F) →+* ℂ),
    Etale u ∧ Etale v ∧ y ≫ u = x ∧ y ≫ v = sMap χ ∧
    u ≫ relativeCubicStrictStructure e p he D hD A C₀ = v ≫ relativeHypersurfaceStructure (relativeStrictPolynomial k F) ∧
    u ⁻¹ᵁ relativeCubicStrictRegularOpen e p he D hD A C₀ =
      v ⁻¹ᵁ ((hypersurfaceInAmbient (relativeStrictPolynomial k F)) ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := R) k)) ∧
    χ.comp (algebraMap R (hypersurfaceRing (relativeStrictPolynomial k F))) = η ∧
    (χ.comp (Ideal.Quotient.mk (Ideal.span {relativeStrictPolynomial k F}))).comp (relativeToricBaseMap (A := R) k).toRingHom =
      (eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map η) := by
  let m := M e p he D hD
  let d := inc e p he D hD A C₀
  let m₀ := mπ e p he D hD
  let m₁ := sπ (R := R)
  let : IsProper m.toBase := cubicRelativeCorrectedModification_proper e p he D hD
  let : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (strictTransformInclusion m.toBase C₀.inclusion m.outside))
  let : LocallyOfFiniteType (d ≫ m₀) := inferInstanceAs (LocallyOfFiniteType (d ≫ m.toBase ≫ cubicRelativeAmbientProjection R))
  obtain ⟨w,hw,hπ⟩ := lift_geometricPoint_of_commonCenterSection a π m.toBase (cubicRelativeFiniteAffineEmbedding R) g
    ha point (eval (p j₀)) hp₁ (sMap η) (x ≫ d) hx
  obtain ⟨k,S,j,v,hOpen,hW,hEt,hj,hK⟩ := relativeCubicStrictNewtonLocal e p he D hD A C₀ F f g π a b
    ha.w hb hCenter hP hStrict (w (IsLocalRing.closedPoint ℂ))
  let : IsOpenImmersion j := hOpen
  let : Etale (Spec.map v) := hEt
  have hRange : Set.range w ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    exact hW
  let w' := IsOpenImmersion.lift j w hRange
  have hw' : w' ≫ j = w := IsOpenImmersion.lift_fac _ _ _
  let a₀ := j ≫ a
  let a₁ := Spec.map v
  let G := relativeStrictPolynomial k F
  let d₁ := hypersurfaceInAmbient G
  let n := (relativeToricBaseMap (A := R) k).toRingHom
  have hSc : sMap f ≫ m₁ = sMap g ≫ m₁ := by
    dsimp only [m₁]
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,hScalar]
  have hO : a ≫ m₀ = π ≫ sMap g ≫ m₁ := by
    change a ≫ m.toBase ≫ cubicRelativeAmbientProjection R = _
    rw [← Category.assoc,ha.w,Category.assoc,Category.assoc,
      cubicRelativeFiniteAffineEmbedding_over]
  have hN : relativeToricPolynomialChart R k ≫ relativeToricToAffine R = sMap n :=
    relativeToricPolynomialChart_toAffine R k
  have hV : a₁ ≫ sMap n = (j ≫ π) ≫ sMap f := by
    change Spec.map v ≫ sMap n = _
    calc
      _ = (Spec.map v ≫ relativeToricPolynomialChart R k) ≫ relativeToricToAffine R := by rw [Category.assoc,hN]
      _ = (j ≫ b) ≫ relativeToricToAffine R := congrArg (· ≫ relativeToricToAffine R) hj.symm
      _ = _ := by rw [Category.assoc,hb,Category.assoc]
  have hCoefficients : sMap n ≫ m₁ = m₁ := by
    dsimp only [m₁]
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun φ : R →+* P (R := R) => sMap φ) (relativeToricBaseMap (A := R) k).comp_algebraMap
  have hS : a₀ ≫ m₀ = a₁ ≫ m₁ := by
    change (j ≫ a) ≫ m₀ = _
    calc
      _ = (j ≫ π) ≫ (sMap g ≫ m₁) := by rw [Category.assoc,Category.assoc,hO]
      _ = ((j ≫ π) ≫ sMap f) ≫ m₁ :=
        (congrArg ((j ≫ π) ≫ ·) hSc.symm).trans (Category.assoc _ _ _).symm
      _ = (a₁ ≫ sMap n) ≫ m₁ := congrArg (· ≫ m₁) hV.symm
      _ = _ := by rw [Category.assoc,hCoefficients]
  let : Etale a₀ := inferInstanceAs (Etale (j ≫ a))
  let : IsClosedImmersion d₁ := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {G}))))
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let : LocallyOfFiniteType (d₁ ≫ m₁) := by
    rw [relativeHypersurfaceInAmbient_over]
    infer_instance
  have hx' : w' ≫ a₀ = x ≫ d := (Category.assoc w' j a).symm.trans
    ((congrArg (· ≫ a) hw').trans hw)
  let y := pullback.lift w' x hx'
  obtain ⟨q,hq,hq₀,hqBase,hL⟩ := smoothLocus_of_equal_closed_pullback a₀ a₁ d d₁ m₀ m₁ hK hS
  let z := y ≫ q
  have hY : y ≫ pullback.snd a₀ d = x := pullback.lift_snd _ _ _
  have hY₀ : y ≫ pullback.fst a₀ d = w' := pullback.lift_fst _ _ _
  have hzOrigin : z ≫ d₁ ≫ sMap (relativeToricBaseMap (A := R) k).toRingHom =
      sMap ((eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map η)) := by
    have hZero : η ∘ (0 : Fin 5 → R) = (0 : Fin 5 → ℂ) := funext fun _ => η.map_zero
    have hE : (eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map η) = η.comp (eval (0 : Fin 5 → R)) :=
      hZero ▸ relativeEvaluation_map η (0 : Fin 5 → R)
    change (y ≫ q) ≫ d₁ ≫ sMap n = _
    calc
      _ = w' ≫ (a₁ ≫ sMap n) := by
        simp only [Category.assoc]
        rw [← Category.assoc q,hq₀,Category.assoc,← Category.assoc y,hY₀]
      _ = w ≫ π ≫ sMap f := by rw [hV,Category.assoc,← Category.assoc w' j,hw']
      _ = sMap (η.comp (eval (0 : Fin 5 → R))) := by
        rw [← Category.assoc w,hπ,Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hp₀,
          ← Spec.map_comp,← CommRingCat.ofHom_comp]
      _ = _ := congrArg (fun τ : P (R := R) →+* ℂ => sMap τ) hE.symm
  obtain ⟨χ,hχ⟩ := Spec.map_surjective z
  have hχOrigin : (χ.hom.comp (Ideal.Quotient.mk (Ideal.span {G}))).comp (relativeToricBaseMap (A := R) k).toRingHom =
      (eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map η) := by
    let Q := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {G}))
    change z ≫ Spec.map Q ≫ sMap n = _ at hzOrigin
    rw [← hχ,← Spec.map_comp,← Spec.map_comp] at hzOrigin
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hzOrigin)
  have hχScalar : χ.hom.comp (algebraMap R (hypersurfaceRing G)) = η := by
    ext r
    have hR := RingHom.congr_fun hχOrigin (MvPolynomial.C r)
    change χ.hom (Ideal.Quotient.mk _ (relativeToricBaseMap k (MvPolynomial.C r))) =
      eval (0 : Fin 5 → ℂ) (MvPolynomial.map η (MvPolynomial.C r)) at hR
    rw [MvPolynomial.map_C,eval_C,relativeToricBaseMap,aeval_C] at hR
    exact hR
  let u := pullback.snd a₀ d
  let l := pullback.fst a₀ d
  have hBase : u ≫ relativeCubicStrictStructure e p he D hD A C₀ = q ≫ relativeHypersurfaceStructure G := by
    change u ≫ d ≫ m₀ = q ≫ relativeHypersurfaceStructure G
    rw [← hqBase,relativeHypersurfaceInAmbient_over]
  have hBoundary := relativeCommonModification_chartOutside_eq e p he D hD f g π a b ha.w hb hCenter k S j v hj
  have hOpen' : u ⁻¹ᵁ relativeCubicStrictRegularOpen e p he D hD A C₀ =
      q ⁻¹ᵁ (d₁ ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := R) k)) := by
    have hU : u ≫ d = l ≫ a₀ := pullback.condition.symm
    change u ⁻¹ᵁ (d ⁻¹ᵁ (m.toBase ⁻¹ᵁ m.outside)) = _
    calc
      _ = (u ≫ d) ⁻¹ᵁ (m.toBase ⁻¹ᵁ m.outside) := (Scheme.Hom.comp_preimage _ _ _).symm
      _ = l ⁻¹ᵁ ((j ≫ a ≫ m.toBase) ⁻¹ᵁ m.outside) := by
        rw [hU,Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage]
        rfl
      _ = l ⁻¹ᵁ (a₁ ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := R) k)) :=
        congrArg (l ⁻¹ᵁ ·) hBoundary
      _ = _ := by rw [← Scheme.Hom.comp_preimage,← hq₀,Scheme.Hom.comp_preimage]
  let : Etale u := inferInstanceAs (Etale (pullback.snd a₀ d))
  refine ⟨k,pullback a₀ d,u,q,y,χ.hom,inferInstance,hq,hY,?_,hBase,hOpen',hχScalar,hχOrigin⟩
  exact hχ.symm

/-- A pointed common comparison at a section transports the nonzero
relative Jacobian minor to every point of the original compact strict divisor there. -/
theorem relativeCubicStrictCenterSmooth (F : MvPolynomial NewtonVariable R) (j₀ : Fin 2)
    {B : Type} [CommRing B] {W : Scheme.{0}}
    (f g : P (R := R) →+* B) (π : W ⟶ Spec (CommRingCat.of B))
    (a : W ⟶ (M e p he D hD).globalModel) (b : W ⟶ cubicRelativeToricScheme R)
    [Etale a] [Etale b]
    (ha : IsPullback a π (M e p he D hD).toBase (sMap g ≫ cubicRelativeFiniteAffineEmbedding R))
    (hb : b ≫ relativeToricToAffine R = π ≫ sMap f)
    (hScalar : f.comp (MvPolynomial.C : R →+* P (R := R)) = g.comp MvPolynomial.C)
    (hCenter : (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map g = (relativeAmpleMonomialIdeal R).map f)
    (hP : g (relativeFiniteDivisorEquation A) = f (rename variableIndex F))
    (hStrict : ∀ k : Fin 29, (hypersurfaceOpenInAmbient (relativeToricMap k F) (relativeExceptionalBoundaryEquation (A := R) k)).ker =
      (hypersurfaceInAmbient (relativeStrictPolynomial k F)).ker)
    (point : B →+* R) (hp₀ : point.comp f = eval (0 : Fin 5 → R)) (hp₁ : point.comp g = eval (p j₀))
    (η : R →+* ℂ)
    (hTrans : ∀ (k : Fin 29) (y : Fin 5 → ℂ), monomialMap k y = 0 → eval y ((relativeStrictPolynomial k F).map η) = 0 →
      ∃ i : Fin 5, eval y (pderiv i ((relativeStrictPolynomial k F).map η)) ≠ 0)
    (x : Spec (.of ℂ) ⟶ X e p he D hD A C₀)
    (hx : (x ≫ inc e p he D hD A C₀) ≫ (M e p he D hD).toBase =
      sMap η ≫ sMap (eval (p j₀)) ≫ cubicRelativeFiniteAffineEmbedding R) :
    x (IsLocalRing.closedPoint ℂ) ∈ (relativeCubicStrictStructure e p he D hD A C₀).smoothLocus := by
  obtain ⟨k,Y,u,v,y,χ,hu,hv,hY,hV,hBase,_,hχScalar,hχOrigin⟩ :=
    exists_relativeCubicStrictCenterChart e p he D hD A C₀ F j₀ f g π a b ha hb hScalar hCenter hP hStrict point hp₀ hp₁ η x hx
  let : Etale u := hu
  let : Etale v := hv
  let s := relativeCubicStrictStructure e p he D hD A C₀
  let t := relativeHypersurfaceStructure (relativeStrictPolynomial k F)
  let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  have hs : sMap χ cp ∈ t.smoothLocus := relativeNewtonSmoothPoint η k _ χ hχScalar hχOrigin (hTrans k)
  rw [← hV] at hs
  change y cp ∈ v ⁻¹ᵁ t.smoothLocus at hs
  rw [OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus.preimage_smoothLocus_eq] at hs
  have hS : y cp ∈ u ⁻¹ᵁ s.smoothLocus := by
    rw [OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus.preimage_smoothLocus_eq,
      smoothLocus_congr hBase]
    exact hs
  change (y ≫ u) cp ∈ s.smoothLocus at hS
  rwa [hY] at hS

#print axioms exists_relativeCubicStrictCenterChart
#print axioms relativeCubicStrictCenterSmooth

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
