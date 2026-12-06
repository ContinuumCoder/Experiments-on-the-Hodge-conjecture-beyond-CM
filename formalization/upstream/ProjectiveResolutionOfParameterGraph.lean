import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import MumfordUpstream.GaussianCompactGraphProjective

/-! Resolve the graph of a morphism defined on a nonempty open of
a smooth projective variety, keeping the open and both projections. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassGraphComparison
open scoped MonoidalCategory AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine

theorem exists_projectiveGraph (W : Variety) {U B : CS} (i : U ⟶ W.toOver)
    (f : U ⟶ B) (Q : SmoothProjective.ProjectivePresentation B.left B.hom)
    (hi : IsOpenImmersion i.left) (hU : Nonempty U.left) :
    ∃ (R : Variety) (u : U ⟶ R.toOver) (r : R.toOver ⟶ W.toOver) (q : R.toOver ⟶ B),
      IsOpenImmersion u.left ∧ u ≫ r = i ∧ u ≫ q = f := by
  let _ : IsOpenImmersion i.left := hi
  let _ : Nonempty U.left := hU
  let _ : IsIntegral W.toOver.left := W.property
  let _ : IsIntegral U.left := isIntegral_of_isOpenImmersion i.left
  let _ : Smooth W.toOver.hom := W.presentation.smooth
  let _ : Smooth U.hom := i.w ▸ inferInstanceAs (Smooth (i.left ≫ W.toOver.hom))
  let _ : IsLocallyNoetherian W.toOver.left := W.presentation.projective.isNoetherian.toIsLocallyNoetherian
  let _ : NoetherianSpace W.toOver.left := by
    let _ : IsNoetherian W.toOver.left := W.presentation.projective.isNoetherian
    infer_instance
  let _ : NoetherianSpace U.left := i.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : IsProper B.hom := Q.isProper
  let _ : IsSeparated B.hom := inferInstance
  let T := W.toOver ⊗ B
  let p := pullback.fst W.toOver.hom B.hom
  let s := pullback.snd W.toOver.hom B.hom
  let a : U.left ⟶ Limits.pullback U.hom B.hom := pullback.lift (𝟙 _) f.left ((Category.id_comp _).trans f.w.symm)
  let e := pullback.congrHom f.w (rfl : B.hom = B.hom)
  let b := pullback.lift (𝟙 U.left) f.left (Category.id_comp (f.left ≫ B.hom))
  have ha : a = b ≫ e.hom := by apply pullback.hom_ext <;> simp [a,b,e]
  let _ : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 U.left) f.left (Category.id_comp (f.left ≫ B.hom))))
  let _ : IsClosedImmersion a := ha.symm ▸ inferInstanceAs (IsClosedImmersion (b ≫ e.hom))
  let c : Limits.pullback U.hom B.hom ⟶ T.left := pullback.map U.hom B.hom W.toOver.hom B.hom
    i.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans i.w.symm) (by simp)
  let _ : IsOpenImmersion c := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    hi (inferInstance : IsOpenImmersion (𝟙 B.left)) i.w.symm (Category.id_comp B.hom).symm
  have hFirst : (a ≫ c) ≫ p = i.left := by
    simp [a,c,p,pullback.map] <;> rfl
  let g : U ⟶ T := Over.homMk (a ≫ c) (by
    change (a ≫ c) ≫ p ≫ W.toOver.hom = _
    rw [← Category.assoc, hFirst, i.w])
  have hf₁ : g.left ≫ p = i.left := hFirst
  have hf₂ : g.left ≫ s = f.left := by simp [g,a,c,s,pullback.map]
  let _ : IsImmersion g.left := inferInstanceAs (IsImmersion (a ≫ c))
  let _ : IsProper W.toOver.hom := W.presentation.isProper
  let _ : T.left.IsSeparated := by
    rw [Scheme.isSeparated_iff]
    change IsSeparated (terminal.from (Limits.pullback W.toOver.hom B.hom))
    rw [← terminal.comp_from (p ≫ W.toOver.hom)]
    infer_instance
  let _ : QuasiCompact g.left := inferInstance
  let K := Albanese.Construction.SegreClosed.tensorProjectivePresentation W.toOver B W.presentation.projective Q
  obtain ⟨R,v,u,_,hu,hv,_⟩ := resolveImagePreservingSource g K
  let r₁ : T ⟶ W.toOver := Over.homMk p rfl
  let r₂ : T ⟶ B := Over.homMk s pullback.condition.symm
  refine ⟨R,u,v ≫ r₁,v ≫ r₂,hu,?_,?_⟩
  · rw [← Category.assoc, hv]
    exact Over.OverMorphism.ext hf₁
  · rw [← Category.assoc, hv]
    exact Over.OverMorphism.ext hf₂

theorem exists_projectiveParameterGraph (W : Variety) {U : CS} (i : U ⟶ W.toOver)
    (f : U ⟶ L) (hi : IsOpenImmersion i.left) (hU : Nonempty U.left) :
    ∃ (R : Variety) (u : U ⟶ R.toOver) (r : R.toOver ⟶ W.toOver) (q : R.toOver ⟶ L),
      IsOpenImmersion u.left ∧ u ≫ r = i ∧ u ≫ q = f := by
  obtain ⟨Q⟩ := parameterLine_projective
  exact exists_projectiveGraph W i f Q hi hU

#print axioms exists_projectiveGraph
#print axioms exists_projectiveParameterGraph

end

end Mumford.Betti
