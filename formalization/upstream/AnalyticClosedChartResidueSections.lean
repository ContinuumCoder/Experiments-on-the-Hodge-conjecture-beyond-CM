import MumfordUpstream.AnalyticClosedChartPointTransport
import MumfordUpstream.AnalyticCartierChartSectionEquivalence

/-! Sectionwise pullback of the actual residue to the closed side of a
Cartesian chart, through the ordinary holomorphic form on the divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)

private abbrev H (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev K (B : Opens (schemeComplexPoints Z)) := preimageOpen k B
private abbrev V (B : Opens (schemeComplexPoints Z)) := (openImageFunctor f).obj B
private abbrev U (B : Opens (schemeComplexPoints Z)) := preimageOpen i (V f B)
private abbrev F (B : Opens (schemeComplexPoints Z)) (q : ℕ) := analyticClosedChartFormPullback k w f i h B q
private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward i
private abbrev L (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev J (B : Opens (schemeComplexPoints Z)) := analyticCartesianOpenMap k w f i h B
private abbrev hJ (B : Opens (schemeComplexPoints Z)) := analyticCartesianOpenMap_smooth i k w f h B

variable {M : SheafOfModules (H Y)} {N : SheafOfModules (H Z)} (e : (analyticOpenModuleRestriction f).obj M ≅ N)
  (q : ℕ) (ρ : M ⟶ (P i).obj (L q))

private abbrev r (B : Opens (schemeComplexPoints Z)) (a : N.val.obj (op B)) :
    DeRhamComplex.forms (E X) (U f i B) q :=
  ρ.val.app (op (V f B)) (e.inv.val.app (op B) a)

/-- The actual residue section expressed on the closed affine open. -/
def closedChartResidueSections (B : Opens (schemeComplexPoints Z)) :
    N.val.obj (op B) →+ DeRhamComplex.forms (E D) (K k B) q where
  toFun := fun a => F k w f i h B q (r f i e q ρ B a)
  map_zero' := by
    change analyticClosedChartFormPullback k w f i h B q (r f i e q ρ B 0) = 0
    rw [holomorphicClosedChartPullback]
    change HolomorphicPullback.pullback (J k w f i h B) (hJ k w f i h B) q
      (ρ.val.app (op (V f B)) (e.inv.val.app (op B) 0)) = 0
    rw [map_zero,map_zero,map_zero]
  map_add' := fun a b => by
    change analyticClosedChartFormPullback k w f i h B q (r f i e q ρ B (a + b)) =
      analyticClosedChartFormPullback k w f i h B q (r f i e q ρ B a) +
        analyticClosedChartFormPullback k w f i h B q (r f i e q ρ B b)
    rw [holomorphicClosedChartPullback,holomorphicClosedChartPullback,holomorphicClosedChartPullback]
    change HolomorphicPullback.pullback (J k w f i h B) (hJ k w f i h B) q
      (ρ.val.app (op (V f B)) (e.inv.val.app (op B) (a+b))) = _
    rw [map_add,map_add,map_add]

theorem closedChartResidueSections_of_original
    (B : Opens (schemeComplexPoints Z)) (a : M.val.obj (op (V f B))) :
    closedChartResidueSections k w f i h e q ρ B (e.hom.val.app (op B) a) =
      F k w f i h B q (ρ.val.app (op (V f B)) a) := by
  let a₀ : ((analyticOpenModuleRestriction f).obj M).val.obj (op B) := a
  have hs := ConcreteCategory.congr_hom (congrArg (fun x => x.val.app (op B)) e.hom_inv_id) a₀
  exact congrArg (fun s : M.val.obj (op (V f B)) => F k w f i h B q (ρ.val.app (op (V f B)) s)) hs

theorem closedChartResidueSections_restrict {B B' : Opens (schemeComplexPoints Z)} (p : B ≤ B')
    (a : N.val.obj (op B')) :
    let v : K k B ≤ K k B' := ((Opens.map (schemeComplexPointsFunctor.map k)).map (homOfLE p)).le
    closedChartResidueSections k w f i h e q ρ B (N.val.map (homOfLE p).op a) =
      HolomorphicPullback.pullback (Opens.inclusion v)
        (contMDiff_inclusion (I := 𝓘(ℂ,E D)) (n := ∞) v) q (closedChartResidueSections k w f i h e q ρ B' a) := by
  intro v
  let a₀ := e.inv.val.app (op B') a
  let z := (openImageFunctor f).map (homOfLE p)
  let u := ((Opens.map (schemeComplexPointsFunctor.map i)).map z).le
  have h₀ : e.inv.val.app (op B) (N.val.map (homOfLE p).op a) = M.val.map z.op a₀ :=
    PresheafOfModules.naturality_apply e.inv.val (homOfLE p).op a
  have h₁ : ρ.val.app (op (V f B)) (M.val.map z.op a₀) =
      (L q).val.map (homOfLE u).op (ρ.val.app (op (V f B')) a₀) :=
    PresheafOfModules.naturality_apply ρ.val z.op a₀
  let g := fun x => F k w f i h B q (ρ.val.app (op (V f B)) x)
  have h₂ := analyticClosedChartFormPullback_restrict k w f i h p q (ρ.val.app (op (V f B')) a₀)
  exact (congrArg g h₀).trans ((congrArg (F k w f i h B q) h₁).trans h₂)

private abbrev pullScalar (B : Opens (schemeComplexPoints Z)) (a : C^∞⟮𝓘(ℂ,E Z), B; 𝓘(ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℂ,E X), U f i B; 𝓘(ℂ), ℂ⟯ :=
  (ModulePushforwardSquare.analyticHolomorphicStructurePullback i).hom.app (op (V f B))
    (scalarOnOpenImage f B a)

theorem closedChartResidueSections_smul (B : Opens (schemeComplexPoints Z))
    (c : C^∞⟮𝓘(ℂ,E Z), B; 𝓘(ℂ), ℂ⟯) (a : N.val.obj (op B)) :
    closedChartResidueSections k w f i h e q ρ B (c • a) =
      (pullScalar f i B c).comp ⟨J k w f i h B,hJ k w f i h B⟩ • closedChartResidueSections k w f i h e q ρ B a := by
  let a₀ : M.val.obj (op (V f B)) := e.inv.val.app (op B) a
  let b : DeRhamComplex.forms (E X) (U f i B) q := ρ.val.app (op (V f B)) a₀
  have he : (show M.val.obj (op (V f B)) from e.inv.val.app (op B) (c • a)) = scalarOnOpenImage f B c • a₀ :=
    ((e.inv.val.app (op B)).hom.map_smul c a).trans (analyticOpenModuleRestriction_smul f M B c a₀)
  have hρ : (show DeRhamComplex.forms (E X) (U f i B) q from
      ρ.val.app (op (V f B)) (scalarOnOpenImage f B c • a₀)) = pullScalar f i B c • b :=
    (ρ.val.app (op (V f B))).hom.map_smul (scalarOnOpenImage f B c) a₀
  exact (congrArg (fun z => F k w f i h B q (ρ.val.app (op (V f B)) z)) he).trans
    ((congrArg (F k w f i h B q) hρ).trans (analyticClosedChartFormPullback_smul k w f i h B q (pullScalar f i B c) b))

theorem closedChartResidueSections_scalar_apply (B : Opens (schemeComplexPoints Z))
    (c : C^∞⟮𝓘(ℂ,E Z), B; 𝓘(ℂ), ℂ⟯) (z : K k B) :
    (pullScalar f i B c).comp ⟨J k w f i h B,hJ k w f i h B⟩ z =
      c ⟨schemeComplexPoints.map k z.val,z.property⟩ := by
  let u := J k w f i h B z
  let x : B := ⟨schemeComplexPoints.map k z.val,z.property⟩
  let y : V f B := ⟨schemeComplexPoints.map f x.val,⟨x.val,x.property,rfl⟩⟩
  have he : k ≫ f = w ≫ i := Over.OverMorphism.ext h.w
  have hy : analyticOpenRestriction i (V f B) u = y :=
    Subtype.ext (congrArg (fun m : D ⟶ Y => schemeComplexPoints.map m z.val)
      he).symm
  exact (congrArg (scalarOnOpenImage f B c) hy).trans (scalarOnOpenImage_apply f B c x)

#print axioms closedChartResidueSections_of_original
#print axioms closedChartResidueSections_restrict
#print axioms closedChartResidueSections_smul
#print axioms closedChartResidueSections_scalar_apply

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
