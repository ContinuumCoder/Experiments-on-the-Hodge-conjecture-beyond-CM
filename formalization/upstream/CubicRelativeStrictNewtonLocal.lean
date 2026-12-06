import MumfordUpstream.CubicRelativeStrictComparison
import MumfordUpstream.CubicRelativeToricScheme
import MumfordUpstream.AffineEtaleOverlap
import OAI.AlgebraicGeometry.Resolution.Blowups.GeneratedBlowupCover

/-! Relative Newton strict charts describe every point of the common étale modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open MumfordUpstream.CubicAmbientTopology
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 220000

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]
private abbrev P := RelativeNewtonCoordinates R
private abbrev sMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

private theorem reesChart_covers {A : Type} [CommRing A] (I : Ideal A)
    (w : ReesGrading.Construction.affineBlowup I) :
    ∃ a : I, w ∈ Set.range (Proj.awayι (ReesGrading.Construction.reesGrade I) (Blowup.Charts.Construction.reesGenerator I a)
      (Blowup.Charts.Construction.reesGenerator_mem I a) one_pos) := by
  have hI : Ideal.span (Set.range (fun x : I => (x : A))) = I := by
    rw [show Set.range (fun x : I => (x : A)) = (I : Set A) from Subtype.range_coe]
    exact le_antisymm (Ideal.span_le.mpr (fun _ h => h)) Ideal.subset_span
  let C := GeneratedBlowupCover.Construction.affineBlowupGeneratorAffineCover I (fun x : I => x) hI
  exact ⟨C.cover.idx w,C.cover.covers w⟩

/-- On a common étale comparison, every point has an affine neighborhood
on which the compact relative strict divisor is the pullback of the toric strict equation. -/
theorem relativeCubicStrictNewtonLocal [IsNoetherianRing R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (A : CubicCoefficients R) (C : RelativeClosedCubic A)
    (F : MvPolynomial NewtonVariable R) {B : Type} [CommRing B] {W : Scheme.{0}}
    (f g : P (R := R) →+* B) (π : W ⟶ Spec (CommRingCat.of B))
    (a : W ⟶ (cubicRelativeCorrectedModification e p he D hD).globalModel) (b : W ⟶ cubicRelativeToricScheme R)
    [Etale a] [Etale b]
    (ha : a ≫ (cubicRelativeCorrectedModification e p he D hD).toBase =
      π ≫ (sMap g ≫ cubicRelativeFiniteAffineEmbedding R))
    (hb : b ≫ relativeToricToAffine R = π ≫ sMap f)
    (hCenter : (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map g = (relativeAmpleMonomialIdeal R).map f)
    (hP : g (relativeFiniteDivisorEquation A) = f (rename variableIndex F))
    (hStrict : ∀ k : Fin 29, (hypersurfaceOpenInAmbient (relativeToricMap k F) (relativeExceptionalBoundaryEquation (A := R) k)).ker =
      (hypersurfaceInAmbient (relativeStrictPolynomial k F)).ker) (w : W) :
    let m := cubicRelativeCorrectedModification e p he D hD
    ∃ (k : Fin 29) (S : CommRingCat.{0}) (j : Spec S ⟶ W) (v : CommRingCat.of (P (R := R)) ⟶ S),
      IsOpenImmersion j ∧ w ∈ Set.range j ∧ Etale (Spec.map v) ∧
      j ≫ b = Spec.map v ≫ relativeToricPolynomialChart R k ∧
      (strictTransformInclusion m.toBase C.inclusion m.outside).ker.comap (j ≫ a) =
        (hypersurfaceInAmbient (relativeStrictPolynomial k F)).ker.comap (Spec.map v) := by
  dsimp only
  let m := cubicRelativeCorrectedModification e p he D hD
  let I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
  have hp : a ≫ m.toBase = (π ≫ sMap g) ≫ m.baseInclusion := ha.trans (Category.assoc _ _ _).symm
  let a' := m.local_isPullback.lift a (π ≫ sMap g) hp
  have ha' : a' ≫ m.localInclusion = a := m.local_isPullback.lift_fst _ _ _
  obtain ⟨i,y,hy⟩ := reesChart_covers I (a' w)
  let i₀ := relativeCubicReesChart e p he D hD i
  have hI : a w ∈ Set.range i₀ := by
    refine ⟨y,?_⟩
    change m.localInclusion (Proj.awayι (ReesGrading.Construction.reesGrade I)
      (Blowup.Charts.Construction.reesGenerator I i) (Blowup.Charts.Construction.reesGenerator_mem I i) one_pos y) = a w
    rw [hy,← Scheme.Hom.comp_apply,ha']
  have hB : b w ∈ (⨆ k, (relativeToricPolynomialChart R k).opensRange) :=
    (relativeToricPolynomialChart_cover R).symm ▸ TopologicalSpace.Opens.mem_top _
  obtain ⟨k,hK⟩ := TopologicalSpace.Opens.mem_iSup.mp hB
  let i₁ := relativeToricPolynomialChart R k
  obtain ⟨S,j,u,v,hOpen,hW,hEtU,hEtV,hEu,hEv⟩ := exists_affine_etale_overlap a b i₀ i₁ hI hK
  let : Etale (Spec.map u) := hEtU
  let : Etale (Spec.map v) := hEtV
  obtain ⟨q,hQ⟩ := Spec.map_surjective (j ≫ π)
  let c := relativeCubicReesConstants e D i
  let n := (relativeToricBaseMap (A := R) k).toRingHom
  have hu_ambient : ((Spec.map u ≫ sMap c) ≫ cubicRelativeFiniteAffineEmbedding R) =
      ((Spec.map q ≫ sMap g) ≫ cubicRelativeFiniteAffineEmbedding R) := by
    have hc : i₀ ≫ m.toBase = sMap c ≫ cubicRelativeFiniteAffineEmbedding R := relativeCubicReesChart_over e p he D hD i
    calc
      _ = (Spec.map u ≫ i₀) ≫ m.toBase := by rw [Category.assoc,Category.assoc,hc]
      _ = j ≫ (a ≫ m.toBase) := (congrArg (· ≫ m.toBase) hEu.symm).trans (Category.assoc _ _ _)
      _ = j ≫ (π ≫ (sMap g ≫ cubicRelativeFiniteAffineEmbedding R)) := congrArg (j ≫ ·) ha
      _ = _ := by rw [← Category.assoc j π,← hQ,Category.assoc (Spec.map q)]
  have hu := (cancel_mono (cubicRelativeFiniteAffineEmbedding R)).mp hu_ambient
  have hv : Spec.map v ≫ sMap n = Spec.map q ≫ sMap f := by
    have hN : i₁ ≫ relativeToricToAffine R = sMap n := relativeToricPolynomialChart_toAffine R k
    calc
      _ = (Spec.map v ≫ i₁) ≫ relativeToricToAffine R := (congrArg (Spec.map v ≫ ·) hN.symm).trans (Category.assoc _ _ _).symm
      _ = j ≫ (b ≫ relativeToricToAffine R) := (congrArg (· ≫ relativeToricToAffine R) hEv.symm).trans (Category.assoc _ _ _)
      _ = j ≫ (π ≫ sMap f) := congrArg (j ≫ ·) hb
      _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sMap f) hQ.symm)
  have hU : u.hom.comp c = q.hom.comp g := by
    rw [← Spec.map_comp,← Spec.map_comp] at hu
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hu)
  have hV : v.hom.comp n = q.hom.comp f := by
    rw [← Spec.map_comp,← Spec.map_comp] at hv
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hv)
  refine ⟨k,S,j,v,hOpen,hW,hEtV,hEv,?_⟩
  rw [hEu]
  exact (relativeCubicStrictComparison_commonChart e p he D hD A C i k F f g q.hom u.hom v.hom hCenter hP hU hV).trans
    (congrArg (fun I => I.comap (Spec.map v)) (hStrict k))

#print axioms relativeCubicStrictNewtonLocal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
