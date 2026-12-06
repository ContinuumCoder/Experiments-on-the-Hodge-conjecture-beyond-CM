import MumfordUpstream.ProjectiveTwistedSimplicial
import MumfordUpstream.ProjectiveTwistedHarmonicRestriction

/-! A harmonic class which vanishes on the augmenting smooth projective
cover has an explicit primitive in the simplicial de Rham total complex. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory Opposite
open OAI
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicTypes.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexAugmentation.DoubleComplex
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexSigns.DoubleComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 3200000

variable (S : SimplicialObject SmoothProjectiveSchemeCat)
  (X : SmoothProjectivePresentation)

abbrev projectionCover := S.obj (op (SimplexCategory.mk 0))

variable (f : (projectionCover S).toOver ⟶ X.toOver)

abbrev simplicialProjectiveAugmentation :
    X.componentDeRhamComplex ⟶ (projectiveDeRhamDoubleComplex S).X 0 :=
  componentDeRhamCochainPullback f

private theorem twistedImageDoubleInclusion_apply (p n : ℕ)
    (a : ((twistedImageDoubleComplex S).X p).X n) :
    ((twistedImageDoubleInclusion S).f p).f n a = a.val := rfl

section
variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

theorem harmonicRestriction_simplicial_total_boundary
    (hAug : simplicialProjectiveAugmentation S X f ≫ (projectiveDeRhamDoubleComplex S).d 0 1 = 0)
    (n : ℕ) (a : ComponentHarmonics X (n+1))
    (ha : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) f
      (componentHarmonicBettiClass X (n+1) a) = 0) :
    let T := (projectiveDeRhamDoubleComplex S).total (ComplexShape.up ℕ)
    ∃ b : T.X (n+1),
      T.d (n+1) (n+1+1) b =
        (augmentationToTotal _ (simplicialProjectiveAugmentation S X f) hAug).f (n+1+1) a.val := by
  let m := n+1+1
  let V : SmoothProjectivePresentation := projectionCover S
  let : ∀ c : irreducibleComponents V.carrier, MeasurableSpace (V.componentVariety c).analyticSpace :=
    fun _ => borel _
  let : ∀ c : irreducibleComponents V.carrier, BorelSpace (V.componentVariety c).analyticSpace :=
    fun _ => ⟨rfl⟩
  obtain ⟨u,hu⟩ := harmonicRestriction_exists_ddc f n a ha
  let y := componentSmoothPullback f m a.val
  change V.componentExteriorDerivative (n+1) (componentTwistedDerivative V n u) = y at hu
  have hImage : y ∈ twistedImage V m := by
    refine ⟨- V.componentExteriorDerivative n u, ?_⟩
    rw [map_neg, componentTwistedDerivative_exterior_anticommute, neg_neg]
    exact hu
  let K := twistedImageDoubleComplex S
  let L := projectiveDeRhamDoubleComplex S
  let j := twistedImageDoubleInclusion S
  let y₀ : (K.X 0).X m := ⟨y,hImage⟩
  have hyD : (K.X 0).d m (m+1) y₀ = 0 := by
    change (twistedImageComplex V).d m (m+1) y₀ = 0
    rw [twistedImageComplex_d]
    apply Subtype.ext
    change V.componentExteriorDerivative m y = 0
    rw [← hu]
    exact V.componentExteriorDerivative_squared (n+1) (componentTwistedDerivative V n u)
  have hyδ : (K.d 0 1).f m y₀ = 0 := by
    have hComm := congrArg (fun g : K.X 0 ⟶ L.X 1 => g.f m y₀) (j.comm 0 1)
    have hδ := ConcreteCategory.congr_hom
      (augmentation_horizontal_zero _ _ hAug m) a.val
    change (L.d 0 1).f m y = 0 at hδ
    change ((L.d 0 1).f m (((j.f 0).f m) y₀)) = ((j.f 1).f m ((K.d 0 1).f m y₀)) at hComm
    apply Subtype.ext
    change ((twistedImageDoubleInclusion S).f 1).f m ((K.d 0 1).f m y₀) = 0
    rw [← hComm, twistedImageDoubleInclusion_apply]
    exact hδ
  let R := K.total (ComplexShape.up ℕ)
  let yT : R.X m := K.ιTotal (ComplexShape.up ℕ) 0 m m (Nat.zero_add m) y₀
  have hCycle : R.d m (m+1) yT = 0 := by
    have hd := ConcreteCategory.congr_hom (iota_d_of_eq K 0 m m (Nat.zero_add m)) y₀
    simp only [pow_zero,one_zsmul] at hd
    change R.d m (m+1) yT =
      K.ιTotal (ComplexShape.up ℕ) 1 m (m+1) (Nat.add_comm 1 m) ((K.d 0 1).f m y₀) +
      K.ιTotal (ComplexShape.up ℕ) 0 (m+1) (m+1) (Nat.zero_add (m+1)) ((K.X 0).d m (m+1) y₀)
      at hd
    simpa only [hyδ,hyD,map_zero,zero_add] using hd
  have hExact := (R.exactAt_iff' (i := n+1) (j := m) (k := m+1)
    (CochainComplex.prev_nat_succ (n+1)) (CochainComplex.next ℕ m)).mp
    (twistedImageTotal_exactAt S m)
  have hRange := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hExact
  have hIn : yT ∈ (R.d (n+1) m).hom.range := by
    change (R.d (n+1) m).hom.range = (R.d m (m+1)).hom.ker at hRange
    rw [hRange]
    exact hCycle
  obtain ⟨b,hb⟩ := hIn
  let τ := HomologicalComplex₂.total.map j (ComplexShape.up ℕ)
  refine ⟨τ.f (n+1) b, ?_⟩
  have hτ := ConcreteCategory.congr_hom (τ.comm (n+1) m) b
  change (L.total (ComplexShape.up ℕ)).d (n+1) m (τ.f (n+1) b) =
    τ.f m (R.d (n+1) m b) at hτ
  rw [hτ, show R.d (n+1) m b = yT from hb]
  have hI := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map (K := K) (L := L) (φ := j) (c₁₂ := ComplexShape.up ℕ)
      0 m m (Nat.zero_add m)) y₀
  change τ.f m yT = L.ιTotal (ComplexShape.up ℕ) 0 m m (Nat.zero_add m) ((j.f 0).f m y₀) at hI
  exact hI
end

#print axioms harmonicRestriction_simplicial_total_boundary

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
