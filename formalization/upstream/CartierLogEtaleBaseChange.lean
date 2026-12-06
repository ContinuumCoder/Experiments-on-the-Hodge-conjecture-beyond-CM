import MumfordUpstream.CartierLogPullbackMap
import MumfordUpstream.CartierKernelPullbackIso

/-! The actual logarithmic sheaf of an effective Cartier divisor
commutes with étale pullback on smooth complex schemes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

private abbrev I {X E : Scheme.{0}} (c : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev Cartier {X E : Scheme.{0}} (c : E ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c

private theorem etalePullbackCartier {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    [IsClosedImmersion c] [IsClosedImmersion d] [Etale f.left] (H : IsPullback d g f.left c) (hc : Cartier c) :
    Cartier d := by
  intro x
  obtain ⟨U,hU,t,ht,hI⟩ := hc (f.left x)
  have hx : x ∈ f.left ⁻¹ᵁ U.1 := hU
  obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  let W : X.left.affineOpens := ⟨V,hV⟩
  obtain ⟨_,hReg,hJ⟩ := etaleCartierChart_pullbackPrincipal c d f g H U W hVU t ht hI
  exact ⟨W,hxV,conormalChartCoefficient f hVU t,hReg,hJ⟩

/-- The native logarithmic module comparison for the actual
Cartesian square of closed subschemes. -/
def cartierLogModuleEtalePullbackIso {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    [IsClosedImmersion c] [IsClosedImmersion d] [Etale f.left] [Smooth X.hom] [Smooth Y.hom]
    (H : IsPullback d g f.left c) (hc : Cartier c) (hd : Cartier d) (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (hJ : Invertible.Scheme.Modules.IsInvertible (I d)) :
    (Scheme.Modules.pullback f.left).obj (cartierLogModule Y c q hI) ≅ cartierLogModule X d q hJ := by
  let H₁ := conormalKernelSheafPullback_isIso c d f g H hI hJ (cartierCover_freeDifferentials Y c hc) q
  let F := cartierLogModulePullbackMap c d f g H hc hd q hI hJ
  let : IsIso F := cartierLogModulePullbackMap_isIso_of_conormal c d f g H hc hd q hI hJ H₁
  exact asIso F

private theorem pullbackCartierIdealSquare {X Y : Scheme.{0}}
    (f : X ⟶ Y) (a : Y.IdealSheafData) (b : X.IdealSheafData) (h : b = a.comap f) :
    ∃ g : b.subscheme ⟶ a.subscheme, IsPullback b.subschemeι g f a.subschemeι := by
  subst b
  let e := a.comapIso f
  let g := e.hom ≫ pullback.snd f a.subschemeι
  refine ⟨g,(IsPullback.of_hasPullback f a.subschemeι).of_iso e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · change pullback.fst f a.subschemeι ≫ 𝟙 _ = e.inv ≫ (a.comap f).subschemeι
    rw [Category.comp_id, a.comapIso_inv_subschemeι f]
  · change pullback.snd f a.subschemeι ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd f a.subschemeι
    rw [Category.comp_id, e.inv_hom_id_assoc]
  · simp
  · simp

/-- If two étale maps pull back the same effective divisor,
they pull back the native logarithmic sheaves to isomorphic modules. -/
theorem cartierLogModules_sameEtaleBoundary
    {X Y Z : Over complexBase} (f : Z ⟶ X) (g : Z ⟶ Y)
    [Etale f.left] [Etale g.left] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    (a : X.left.IdealSheafData) (b : Y.left.IdealSheafData)
    (ha : Cartier a.subschemeι) (hb : Cartier b.subschemeι)
    (hI : Invertible.Scheme.Modules.IsInvertible (I a.subschemeι))
    (hJ : Invertible.Scheme.Modules.IsInvertible (I b.subschemeι))
    (h : a.comap f.left = b.comap g.left) (q : ℕ) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (cartierLogModule X a.subschemeι q hI) ≅
      (Scheme.Modules.pullback g.left).obj (cartierLogModule Y b.subschemeι q hJ)) := by
  let c := a.comap f.left
  obtain ⟨r,Hr⟩ := pullbackCartierIdealSquare f.left a c rfl
  obtain ⟨s,Hs⟩ := pullbackCartierIdealSquare g.left b c h
  have hc : Cartier c.subschemeι := etalePullbackCartier a.subschemeι c.subschemeι f r Hr ha
  have hK := cartierIdealModule_isInvertible c.subschemeι hc
  let A := cartierLogModuleEtalePullbackIso a.subschemeι c.subschemeι f r Hr ha hc q hI hK
  let B := cartierLogModuleEtalePullbackIso b.subschemeι c.subschemeι g s Hs hb hc q hJ hK
  exact ⟨A ≪≫ B.symm⟩

#print axioms cartierLogModules_sameEtaleBoundary

/-- The inverse ideal lines agree when the pulled-back Cartier ideals agree. -/
theorem cartierPoleModules_sameEtaleDivisor
    {X Y Z : Over complexBase} (f : Z ⟶ X) (g : Z ⟶ Y)
    [Etale f.left] [Etale g.left]
    (a : X.left.IdealSheafData) (b : Y.left.IdealSheafData)
    (ha : Cartier a.subschemeι) (hb : Cartier b.subschemeι)
    (h : a.comap f.left = b.comap g.left) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (poleLine X a.subschemeι) ≅
      (Scheme.Modules.pullback g.left).obj (poleLine Y b.subschemeι)) := by
  let c := a.comap f.left
  obtain ⟨r,Hr⟩ := pullbackCartierIdealSquare f.left a c rfl
  obtain ⟨s,Hs⟩ := pullbackCartierIdealSquare g.left b c h
  have hc : Cartier c.subschemeι := etalePullbackCartier a.subschemeι c.subschemeι f r Hr ha
  exact ⟨cartierPoleModulePullbackIso a.subschemeι c.subschemeι f.left r Hr ha hc ≪≫
    (cartierPoleModulePullbackIso b.subschemeι c.subschemeι g.left s Hs hb hc).symm⟩

#print axioms cartierPoleModules_sameEtaleDivisor

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
