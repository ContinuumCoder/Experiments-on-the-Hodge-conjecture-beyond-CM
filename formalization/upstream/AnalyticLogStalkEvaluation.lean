import MumfordUpstream.AffineAnalyticLogStalkGenerators

/-! Evaluation of residue at a point of the strict divisor is determined
by algebraic sections of the adapted Cartier coefficient module. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

section PointEvaluation

variable {T₀ : TopCat.{0}} (F₀ : T₀.Presheaf AddCommGrpCat.{0}) (x₀ : T₀)
  (val : ∀ (V : Opens T₀), x₀ ∈ V → (F₀.obj (op V) ⟶ AddCommGrpCat.of ℂ))
  (hval : ∀ {V W : Opens T₀} (j : V ⟶ W) (hx : x₀ ∈ V),
    F₀.map j.op ≫ val V hx = val W (j.le hx))

/-- Restriction-invariant section evaluations define an evaluation of germs. -/
def evaluationOnStalk : F₀.stalk x₀ ⟶ AddCommGrpCat.of ℂ :=
  colimit.desc ((OpenNhds.inclusion x₀).op ⋙ F₀)
    { pt := AddCommGrpCat.of ℂ
      ι :=
        { app := fun V => val V.unop.1 V.unop.2
          naturality := by
            intro V W j
            change F₀.map (((OpenNhds.inclusion x₀).op).map j) ≫ val W.unop.1 W.unop.2 =
              val V.unop.1 V.unop.2 ≫ 𝟙 _
            rw [Category.comp_id]
            exact hval ((OpenNhds.inclusion x₀).map j.unop) W.unop.2 } }

theorem evaluationOnStalk_germ (V : Opens T₀) (hx : x₀ ∈ V) :
    F₀.germ V x₀ hx ≫ evaluationOnStalk F₀ x₀ val hval = val V hx :=
  colimit.ι_desc _ _

end PointEvaluation

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]

private abbrev Z := affineComplexScheme A
private abbrev T := schemeComplexPointsFunctor.obj (Z A)
private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev F := StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)
private abbrev L (q : ℕ) (g : A) (hg : IsRegular g) := affineCartierLogModule A (q+1) g hg
private abbrev P (q : ℕ) (g : A) (hg : IsRegular g) : (T A).Presheaf AddCommGrpCat.{0} :=
  ((SheafOfModules.toSheaf.{0} (H A)).obj ((F A).obj (L A q g hg))).obj

/-- Two residue evaluations which are linear over holomorphic functions
evaluated at the point agree once both take the same values on algebraic
logarithmic sections. -/
theorem analyticPrincipalLogStalkEvaluation_eq_of_units {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (q : ℕ) (g : A) (hg : IsRegular g) (hd : D ℂ A g = b j)
    (x : T A) (ev : ∀ V : Opens (T A), x ∈ V → (H A).obj.obj (op V) → ℂ)
    (p r : (P A q g hg).stalk x ⟶ AddCommGrpCat.of ℂ)
    (hp : ∀ (V : Opens (T A)) (hx : x ∈ V) (c : (H A).obj.obj (op V))
      (w : ((F A).obj (L A q g hg)).val.obj (op V)),
      p ((P A q g hg).germ V x hx (c • w)) = ev V hx c * p ((P A q g hg).germ V x hx w))
    (hr : ∀ (V : Opens (T A)) (hx : x ∈ V) (c : (H A).obj.obj (op V))
      (w : ((F A).obj (L A q g hg)).val.obj (op V)),
      r ((P A q g hg).germ V x hx (c • w)) = ev V hx c * r ((P A q g hg).germ V x hx w))
    (hUnit : ∀ (V : Opens (T A)) (hx : x ∈ V) (w : (L A q g hg).val.obj (op ⊤)),
      p ((P A q g hg).germ V x hx (analyticUnitSectionOn (Z A) V w)) =
        r ((P A q g hg).germ V x hx (analyticUnitSectionOn (Z A) V w))) : p = r := by
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨V,hx,c,v,hv⟩ := analyticPrincipalLogStalk_expansion A b j q g hg hd x w
  let a (k : Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) :=
    analyticUnitSectionOn (Z A) V
      (affineLogNumeratorSection A (q+1) g hg (principalLogNumeratorGenerators q g (v k)))
  change (P A q g hg).germ V x hx (∑ k, c k • a k) = w at hv
  rw [← hv,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hp,hr]
  exact congrArg (ev V hx (c k) * ·) (hUnit V hx _)

#print axioms analyticPrincipalLogStalkEvaluation_eq_of_units
#print axioms evaluationOnStalk_germ

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
