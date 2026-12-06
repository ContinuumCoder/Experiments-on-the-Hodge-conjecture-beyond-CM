import MumfordUpstream.AffineOpenComplexStructure
import MumfordUpstream.AffineOpenSchemeIdealCoordinates
import MumfordUpstream.AffineCrossingChartDescent
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Étale residue charts on a smooth complex scheme descend to actual
Zariski opens at points of the strict divisor. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open Mumford.Cubic AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev quotientIdeal {R : CommRingCat.{0}} (g : R) : (Spec R).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker

theorem exists_zariskiResidue_near_smoothPoint
    (Y : Over complexBase) [Smooth Y.hom] (I E : Y.left.IdealSheafData)
    {S : CommRingCat.{0}} [Algebra ℂ S] (p : Spec S ⟶ Y.left) [Etale p]
    (hpℂ : p ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ S)))
    {κ : Type} [Fintype κ] [LinearOrder κ] (c : AffineCrossingData S κ)
    (hpG : I.comap p = quotientIdeal c.g) (hpT : E.comap p = quotientIdeal c.t)
    (x : Spec S) (hxG : c.g ∈ x.asIdeal)
    (V W : Y.left.affineOpens) (hxV : p x ∈ V.1) (hxW : p x ∈ W.1)
    (g : Γ(Y.left,V.1)) (t : Γ(Y.left,W.1))
    (hg : I.ideal V = Ideal.span {g}) (ht : E.ideal W = Ideal.span {t}) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ Y.left),
      IsOpenImmersion j ∧ p x ∈ Set.range j ∧
      j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      I.comap j = quotientIdeal z.g ∧ E.comap j = quotientIdeal z.t ∧
      ∀ n, (z.logResidueShortComplex n).ShortExact := by
  classical
  obtain ⟨U,hUV,hxU,hUa,hFree⟩ := SmoothAffineFormBasis.exists_affineFree_differentials_within
    Y (V.1 ⊓ W.1) (p x) ⟨hxV,hxW⟩
  let Uₐ : Y.left.affineOpens := ⟨U,hUa⟩
  let R := Γ(Y.left,U)
  let j := hUa.fromSpec
  let g' := Y.left.presheaf.map (homOfLE (hUV.trans inf_le_left)).op g
  let t' := Y.left.presheaf.map (homOfLE (hUV.trans inf_le_right)).op t
  have hIU : I.ideal Uₐ = Ideal.span {g'} := by
    rw [← I.map_ideal (U := Uₐ) (V := V) (hUV.trans inf_le_left),hg,Ideal.map_span,Set.image_singleton]
    rfl
  have hEU : E.ideal Uₐ = Ideal.span {t'} := by
    rw [← E.map_ideal (U := Uₐ) (V := W) (hUV.trans inf_le_right),ht,Ideal.map_span,Set.image_singleton]
    rfl
  have hIJ : I.comap j = quotientIdeal g' :=
    (ideal_comap_fromSpec_eq_affineQuotient Uₐ I).trans
      (congrArg (fun L : Ideal R => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))).ker) hIU)
  have hEJ : E.comap j = quotientIdeal t' :=
    (ideal_comap_fromSpec_eq_affineQuotient Uₐ E).trans
      (congrArg (fun L : Ideal R => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))).ker) hEU)
  have hj : j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := affineFromSpec_complexStructure Y hUa
  let : Algebra.Smooth ℂ R := affineFromSpec_ringSmooth Y hUa
  let : Module.Free R Ω[R⁄ℂ] := hFree
  let ι := Module.Free.ChooseBasisIndex R Ω[R⁄ℂ]
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hxj : p x ∈ Set.range j := hUa.range_fromSpec.symm ▸ hxU
  obtain ⟨f,z,hx',hI',hE',hSES⟩ := exists_zariskiResidue_on_affineOpen Y.hom I E j p hj hpℂ
    (Module.Free.chooseBasis R Ω[R⁄ℂ]) c g' t' hIJ hEJ hpG hpT x hxj hxG
  let A := CommRingCat.of (Localization.Away f)
  let l := CommRingCat.ofHom (algebraMap R A)
  let ιj := Spec.map l ≫ j
  have hA : ιj ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    dsimp only [ιj]
    rw [Category.assoc,hj,← Spec.map_comp]
    congr 1
  exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,ιj,inferInstance,hx',hA,hI',hE',hSES⟩

#print axioms exists_zariskiResidue_near_smoothPoint

end
end MumfordUpstream
