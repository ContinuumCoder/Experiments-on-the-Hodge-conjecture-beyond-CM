import MumfordUpstream.AnalyticLogStalkEvaluation

/-! A pointwise analytic residue comparison can be established on a
single normalized chart by checking just algebraic generators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open KaehlerDifferential Module Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]

private abbrev Z := affineComplexScheme A
private abbrev T := schemeComplexPointsFunctor.obj (Z A)
private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev L (q : ℕ) (g : A) (hg : IsRegular g) := affineCartierLogModule A (q+1) g hg
private abbrev M (q : ℕ) (g : A) (hg : IsRegular g) :=
  (StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).obj (L A q g hg)
private abbrev P (q : ℕ) (g : A) (hg : IsRegular g) :=
  ((SheafOfModules.toSheaf.{0} (H A)).obj (M A q g hg)).obj

variable (q : ℕ) (g : A) (hg : IsRegular g)

theorem analyticUnitSectionOn_res
    {W V : Opens (T A)} (i : W ⟶ V) (a : (L A q g hg).val.obj (op ⊤)) :
    (P A q g hg).map i.op (analyticUnitSectionOn (Z A) V a) =
      analyticUnitSectionOn (Z A) W a := by
  let B : (T A).Presheaf AddCommGrpCat.{0} := P A q g hg
  let b : B.obj (op ⊤) :=
    ((StructureMorphism.holomorphicModuleAnalytificationAdjunction (Z A)).unit.app
      (L A q g hg)).val.app (op ⊤) a
  let j : V ⟶ ⊤ := homOfLE le_top
  have h := ConcreteCategory.congr_hom (B.map_comp j.op i.op) b
  have he : j.op ≫ i.op = (homOfLE (le_top : W ≤ ⊤)).op := Subsingleton.elim _ _
  rw [he] at h
  exact h.symm

theorem analyticPrincipalLogSectionEvaluation_eq_of_units
    {ι : Type} [Fintype ι] [LinearOrder ι] (b : Basis ι A Ω[A⁄ℂ]) (j : ι)
    (hd : D ℂ A g = b j) (x : T A) (S : Opens (T A))
    (ev : ∀ (V : Opens (T A)), x ∈ V → (H A).obj.obj (op V) → ℂ)
    (p r : ∀ (V : Opens (T A)), V ≤ S → x ∈ V →
      ((M A q g hg).val.obj (op V) →+ ℂ))
    (hpRes : ∀ {W V : Opens (T A)} (i : W ⟶ V) (hVS : V ≤ S) (hx : x ∈ W)
      (s : (M A q g hg).val.obj (op V)),
      p W (i.le.trans hVS) hx ((P A q g hg).map i.op s) = p V hVS (i.le hx) s)
    (hrRes : ∀ {W V : Opens (T A)} (i : W ⟶ V) (hVS : V ≤ S) (hx : x ∈ W)
      (s : (M A q g hg).val.obj (op V)),
      r W (i.le.trans hVS) hx ((P A q g hg).map i.op s) = r V hVS (i.le hx) s)
    (hp : ∀ (V : Opens (T A)) (hVS : V ≤ S) (hx : x ∈ V) (c : (H A).obj.obj (op V))
      (s : (M A q g hg).val.obj (op V)), p V hVS hx (c • s) = ev V hx c * p V hVS hx s)
    (hr : ∀ (V : Opens (T A)) (hVS : V ≤ S) (hx : x ∈ V) (c : (H A).obj.obj (op V))
      (s : (M A q g hg).val.obj (op V)), r V hVS hx (c • s) = ev V hx c * r V hVS hx s)
    (hUnit : ∀ (V : Opens (T A)) (hVS : V ≤ S) (hx : x ∈ V) (w : (L A q g hg).val.obj (op ⊤)),
      p V hVS hx (analyticUnitSectionOn (Z A) V w) = r V hVS hx (analyticUnitSectionOn (Z A) V w))
    (hS : x ∈ S) (a : (M A q g hg).val.obj (op S)) :
    p S le_rfl hS a = r S le_rfl hS a := by
  classical
  let B : (T A).Presheaf AddCommGrpCat.{0} := P A q g hg
  obtain ⟨V,hV,c,v,hv⟩ := analyticPrincipalLogStalk_expansion A b j q g hg hd x (B.germ S x hS a)
  let z (i : Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) :=
    affineLogNumeratorSection A (q+1) g hg (principalLogNumeratorGenerators q g (v i))
  let s := fun (i : Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) => analyticUnitSectionOn (Z A) V (z i)
  change B.germ V x hV (∑ k, c k • s k) = B.germ S x hS a at hv
  obtain ⟨W,hW,i,k,he⟩ := B.germ_eq x hV hS _ _ hv
  let u := ((H A).obj.map i.op)
  have hW' : W ≤ S := k.le
  have hSum : B.map i.op (∑ j, c j • s j) =
      ∑ j, u (c j) • analyticUnitSectionOn (Z A) W (z j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj := (M A q g hg).val.map_smul i.op (c j) (s j)
    exact hj.trans (congrArg (fun w => u (c j) • w) (analyticUnitSectionOn_res A q g hg i (z j)))
  rw [← hpRes k le_rfl hW a,← hrRes k le_rfl hW a,← he,hSum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp,hr,hUnit]

#print axioms analyticPrincipalLogSectionEvaluation_eq_of_units

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
