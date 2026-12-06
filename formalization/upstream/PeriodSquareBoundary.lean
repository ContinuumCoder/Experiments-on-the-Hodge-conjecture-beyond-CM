import MumfordUpstream.CyclicPeriodSquareLift
import MumfordUpstream.PeriodIntervalChainNaturality
import OAI.AlgebraicTopology.Singular.SubdivisionAffine

/-! The two literal singular triangles of the lifted square give the
boundary identity for a displacement of a closed interval difference. -/

namespace MumfordUpstream

open CategoryTheory Opposite Convexity Set
open CyclicPeriodCompactCurve
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Singular.SubdivisionAffine
open scoped Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev S := closedIntervalSquare
private abbrev I := TopCat.I

private theorem triangle_secondWeight (w : StdSimplex ℝ (Fin 3)) : w 2 ∈ Icc (0 : ℝ) 1 := by
  have h := w.total_of_fintype
  rw [Fin.sum_univ_three] at h
  exact ⟨w.weights_nonneg 2,by linarith [w.weights_nonneg 0,w.weights_nonneg 1]⟩

private theorem triangle_secondPlusThirdWeight (w : StdSimplex ℝ (Fin 3)) :
    w 1+w 2 ∈ Icc (0 : ℝ) 1 := by
  have h := w.total_of_fintype
  rw [Fin.sum_univ_three] at h
  exact ⟨add_nonneg (w.weights_nonneg 1) (w.weights_nonneg 2),by linarith [w.weights_nonneg 0]⟩

private def triangleRight : C(StdSimplex ℝ (Fin 3), S) :=
  ⟨fun w => ⟨(w 1+w 2,w 2),⟨triangle_secondPlusThirdWeight w,triangle_secondWeight w⟩⟩,
    (((StdSimplex.continuous_weights_apply ℝ 1).add (StdSimplex.continuous_weights_apply ℝ 2)).prodMk
      (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _⟩

private def triangleLeft : C(StdSimplex ℝ (Fin 3), S) :=
  ⟨fun w => ⟨(w 2,w 1+w 2),⟨triangle_secondWeight w,triangle_secondPlusThirdWeight w⟩⟩,
    ((StdSimplex.continuous_weights_apply ℝ 2).prodMk
      ((StdSimplex.continuous_weights_apply ℝ 1).add (StdSimplex.continuous_weights_apply ℝ 2))).subtype_mk _⟩

private theorem squareFace_weights (t : I) (i : Fin 3) :
    let w := StdSimplex.map i.succAbove (TopCat.stdSimplexHomeomorphI.symm t)
    (w 1,w 2) =
      if i = 0 then (1-t.down.val,t.down.val) else if i = 1 then (0,t.down.val) else (t.down.val,0) := by
  let w := TopCat.stdSimplexHomeomorphI.symm t
  have ht : w 1 = t.down.val := by
    change (TopCat.stdSimplexHomeomorphI (TopCat.stdSimplexHomeomorphI.symm t)).down.val = _
    rw [Homeomorph.apply_symm_apply]
  have hw := StdSimplex.total_of_fintype (w := w)
  rw [Fin.sum_univ_two,ht] at hw
  by_cases i₀ : i = 0
  · subst i
    have h₁ : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    have h₂ : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    change (StdSimplex.map (0 : Fin 3).succAbove w 1,StdSimplex.map (0 : Fin 3).succAbove w 2) = _
    rw [← h₁,← h₂,stdSimplex_map_apply_injective _ Fin.succAbove_right_injective,
      stdSimplex_map_apply_injective _ Fin.succAbove_right_injective,ht]
    change (w 0,t.down.val) = (1-t.down.val,t.down.val)
    exact Prod.ext (by linarith) rfl
  by_cases i₁ : i = 1
  · subst i
    simp only [one_ne_zero,↓reduceIte]
    have h₂ : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    change (StdSimplex.map (1 : Fin 3).succAbove w 1,StdSimplex.map (1 : Fin 3).succAbove w 2) = _
    rw [stdSimplex_map_apply_eq_zero_of_not_mem_range _ _ _ (by decide),
      ← h₂,stdSimplex_map_apply_injective _ Fin.succAbove_right_injective,ht]
  · have i₂ : i = 2 := Fin.ext (by omega)
    subst i
    simp only [i₀,i₁,↓reduceIte]
    have h₁ : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
    change (StdSimplex.map (2 : Fin 3).succAbove w 1,StdSimplex.map (2 : Fin 3).succAbove w 2) = _
    rw [stdSimplex_map_apply_eq_zero_of_not_mem_range (2 : Fin 3).succAbove w 2 (by decide),
      ← h₁,stdSimplex_map_apply_injective _ Fin.succAbove_right_injective,ht]

def horizontalEdge (v : unitInterval) : I ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun t => ⟨(t.down.val,v.val),⟨t.down.property,v.property⟩⟩,
    (((continuous_subtype_val.comp continuous_uliftDown).prodMk continuous_const)).subtype_mk _⟩

def verticalEdge (v : unitInterval) : I ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun t => ⟨(v.val,t.down.val),⟨v.property,t.down.property⟩⟩,
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_uliftDown))).subtype_mk _⟩

private def diagonalEdge : I ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun t => ⟨(t.down.val,t.down.val),⟨t.down.property,t.down.property⟩⟩,
    (((continuous_subtype_val.comp continuous_uliftDown).prodMk
      (continuous_subtype_val.comp continuous_uliftDown))).subtype_mk _⟩

private abbrev Y := TopCat.of S
private abbrev K := TopCat.toSSet.obj Y

private def simplexOfSquare (f : C(StdSimplex ℝ (Fin 3), S)) : K _⦋2⦌ :=
  (Y.toSSetObjEquiv (op ⦋2⦌)).symm f

private theorem simplexOfSquare_face (T : C(StdSimplex ℝ (Fin 3), S)) (i : Fin 3) (t : I) :
    (TopCat.toSSetObj₁Equiv (K.δ i (simplexOfSquare T))) t =
      T (StdSimplex.map i.succAbove (TopCat.stdSimplexHomeomorphI.symm t)) := by
  have h := ConcreteCategory.congr_hom (singularSimplexTopCatMap_delta Y 1 (simplexOfSquare T) i)
    (TopCat.stdSimplexHomeomorphI.symm t)
  change T (StdSimplex.map i.succAbove (TopCat.stdSimplexHomeomorphI.symm t)) =
      (TopCat.toSSetObj₁Equiv (K.δ i (simplexOfSquare T))) t at h
  exact h.symm

private theorem simplexRight_face (i : Fin 3) :
    TopCat.toSSetObj₁Equiv (K.δ i (simplexOfSquare triangleRight)) =
      if i = 0 then verticalEdge 1 else if i = 1 then diagonalEdge else horizontalEdge 0 := by
  apply TopCat.ext
  intro t
  rw [simplexOfSquare_face]
  apply Subtype.ext
  refine (congrArg (fun q : ℝ × ℝ => (q.1 + q.2,q.2)) (squareFace_weights t i)).trans ?_
  by_cases h₀ : i = 0
  · simp only [h₀,if_pos rfl]
    change ((1-t.down.val)+t.down.val,t.down.val) = ((1 : ℝ),t.down.val)
    exact Prod.ext (by ring) rfl
  · by_cases h₁ : i = 1
    · simp only [h₀,h₁,one_ne_zero,↓reduceIte,zero_add]
      rfl
    · simp only [h₀,h₁,↓reduceIte,add_zero]
      rfl

private theorem simplexLeft_face (i : Fin 3) :
    TopCat.toSSetObj₁Equiv (K.δ i (simplexOfSquare triangleLeft)) =
      if i = 0 then horizontalEdge 1 else if i = 1 then diagonalEdge else verticalEdge 0 := by
  apply TopCat.ext
  intro t
  rw [simplexOfSquare_face]
  apply Subtype.ext
  refine (congrArg (fun q : ℝ × ℝ => (q.2,q.1 + q.2)) (squareFace_weights t i)).trans ?_
  by_cases h₀ : i = 0
  · simp only [h₀,if_pos rfl]
    change (t.down.val,(1-t.down.val)+t.down.val) = (t.down.val,(1 : ℝ))
    exact Prod.ext rfl (by ring)
  · by_cases h₁ : i = 1
    · simp only [h₀,h₁,one_ne_zero,↓reduceIte,zero_add]
      rfl
    · simp only [h₀,h₁,↓reduceIte,add_zero]
      rfl

open EvaluationNaturality

/-- The actual native square prism gives the difference of the
horizontal paths along with its two vertical paths. -/
theorem periodSquareBoundary {X : TopCat.{0}} (F : C(S,X)) :
    ∃ u : (Evaluation.singularScalarChains (R := ℚ) X).X 2,
      (Evaluation.singularScalarChains (R := ℚ) X).d 2 1 u =
        periodEdge (R := ℚ) (horizontalEdge 0 ≫ TopCat.ofHom F) +
        periodEdge (R := ℚ) (verticalEdge 1 ≫ TopCat.ofHom F) -
        periodEdge (R := ℚ) (horizontalEdge 1 ≫ TopCat.ofHom F) -
        periodEdge (R := ℚ) (verticalEdge 0 ≫ TopCat.ofHom F) := by
  let C := Evaluation.singularScalarChains (R := ℚ) Y
  let a := ChainDual.simplexChain (R := ℚ) K (simplexOfSquare triangleRight)
  let b := ChainDual.simplexChain (R := ℚ) K (simplexOfSquare triangleLeft)
  have hR : C.d 2 1 a = periodEdge (R := ℚ) (verticalEdge 1) - periodEdge (R := ℚ) diagonalEdge +
      periodEdge (R := ℚ) (horizontalEdge 0) := by
    have face (i : Fin 3) := congrArg TopCat.toSSetObj₁Equiv.symm (simplexRight_face i)
    simp only [Equiv.symm_apply_apply] at face
    change C.d 2 1 (ChainDual.simplexChain (R := ℚ) K _) = _
    rw [ChainDual.simplexChain_boundary (n := 1),Fin.sum_univ_three,face 0,face 1,face 2]
    norm_num [periodEdge]
    abel
  have hL : C.d 2 1 b = periodEdge (R := ℚ) (horizontalEdge 1) - periodEdge (R := ℚ) diagonalEdge +
      periodEdge (R := ℚ) (verticalEdge 0) := by
    have face (i : Fin 3) := congrArg TopCat.toSSetObj₁Equiv.symm (simplexLeft_face i)
    simp only [Equiv.symm_apply_apply] at face
    change C.d 2 1 (ChainDual.simplexChain (R := ℚ) K _) = _
    rw [ChainDual.simplexChain_boundary (n := 1),Fin.sum_univ_three,face 0,face 1,face 2]
    norm_num [periodEdge]
    abel
  have h : C.d 2 1 (a-b) = periodEdge (R := ℚ) (horizontalEdge 0) +
      periodEdge (R := ℚ) (verticalEdge 1) - periodEdge (R := ℚ) (horizontalEdge 1) -
      periodEdge (R := ℚ) (verticalEdge 0) := by
    rw [map_sub,hR,hL]
    abel
  let F' := singularScalarChainMap (R := ℚ) (TopCat.ofHom F)
  refine ⟨F'.f 2 (a-b),?_⟩
  have he := ConcreteCategory.congr_hom (F'.comm 2 1) (a-b)
  simp only [ConcreteCategory.comp_apply] at he
  rw [he,h,map_sub,map_sub,map_add]
  exact congrArg₂ Sub.sub
    (congrArg₂ Sub.sub (congrArg₂ Add.add (periodEdge_pushforward _ _) (periodEdge_pushforward _ _))
      (periodEdge_pushforward _ _)) (periodEdge_pushforward _ _)

/-- A simultaneous displacement of the two interval edges leaves
their closed difference class unchanged when the vertical sides
agree. -/
theorem periodSquareDifference_homology {X : TopCat.{0}} (F G : C(S,X))
    (hSides : ∀ v : Bool, verticalEdge (if v then 1 else 0) ≫ TopCat.ofHom F =
      verticalEdge (if v then 1 else 0) ≫ TopCat.ofHom G) :
    let a := horizontalEdge 0 ≫ TopCat.ofHom F
    let a' := horizontalEdge 1 ≫ TopCat.ofHom F
    let c := horizontalEdge 0 ≫ TopCat.ofHom G
    let c' := horizontalEdge 1 ≫ TopCat.ofHom G
    ∀ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (h₀' : c' 0 = a' 0) (h₁' : c' 1 = a' 1),
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a' c' h₀' h₁') := by
  intro a a' c c' h₀ h₁ h₀' h₁'
  obtain ⟨u,hu⟩ := periodSquareBoundary F
  obtain ⟨v,hv⟩ := periodSquareBoundary G
  apply (ChainRepresentatives.chainClass_eq_iff_exists _ 1 _ _).mpr
  refine ⟨v-u,?_⟩
  change (Evaluation.singularScalarChains (R := ℚ) X).d 2 1 (v-u) =
    (periodEdge (R := ℚ) c-periodEdge (R := ℚ) a) - (periodEdge (R := ℚ) c'-periodEdge (R := ℚ) a')
  have hL := hSides false
  have hR := hSides true
  change verticalEdge 0 ≫ TopCat.ofHom F = verticalEdge 0 ≫ TopCat.ofHom G at hL
  change verticalEdge 1 ≫ TopCat.ofHom F = verticalEdge 1 ≫ TopCat.ofHom G at hR
  rw [map_sub,hu,hv,hL,hR]
  dsimp only [a,a',c,c']
  abel

#print axioms periodSquareBoundary
#print axioms periodSquareDifference_homology

end

end MumfordUpstream
