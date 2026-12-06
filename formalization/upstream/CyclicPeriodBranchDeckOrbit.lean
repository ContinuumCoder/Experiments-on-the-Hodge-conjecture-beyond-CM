import MumfordUpstream.CyclicPeriodAdjacentDeckPairing

/-! The deck group acts transitively on the actual points of a finite
ramification fibre, with the residue of the deck exponent recording
the branch disk. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)

def compactPeriodPositiveDeck (n : ℕ) : X b p hp ⟶ X b p hp :=
  compactPeriodDeckPointMap b p hp (positivePrimitiveDeckRoot b ^ n) (by
    rw [pow_right_comm,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow])

theorem compactPeriodPositiveDeck_of_local (i : IncidenceIndex) (n : ℕ) :
    compactPeriodPositiveDeck b p hp (branchExponent b i*n) = stabilizerDeck b p hp i n := rfl

theorem compactPeriodPositiveDeck_add (n k : ℕ) :
    compactPeriodPositiveDeck b p hp (n+k) =
      compactPeriodPositiveDeck b p hp n ≫ compactPeriodPositiveDeck b p hp k := by
  unfold compactPeriodPositiveDeck
  rw [deckPointMap_comp]
  exact deckPointMap_congr_scalar b p hp _ _ (pow_add _ _ _)

theorem compactPeriodPositiveDeck_mod (n : ℕ) :
    compactPeriodPositiveDeck b p hp n = compactPeriodPositiveDeck b p hp (n % b.coverDegree) := by
  have hRoot := positivePrimitiveDeckRoot_isPrimitive b
  unfold compactPeriodPositiveDeck
  apply deckPointMap_congr_scalar b p hp
  nth_rw 1 [← Nat.mod_add_div n b.coverDegree]
  rw [pow_add,pow_mul,hRoot.pow_eq_one,one_pow,mul_one]

/-- The local deck action depends only on the residue modulo the
ramification index. -/
theorem stabilizerDeck_mod (i : IncidenceIndex) (n : ℕ) :
    stabilizerDeck b p hp i n = stabilizerDeck b p hp i (n % ramificationIndex b i) := by
  let m := ramificationIndex b i
  let e := branchExponent b i
  let z := positivePrimitiveDeckRoot b
  unfold stabilizerDeck
  apply deckPointMap_congr_scalar b p hp
  change z^(e*n) = z^(e*(n%m))
  have hExp : e*(m*(n/m)) = b.coverDegree*(n/m) := by
    rw [← mul_assoc,show e*m = b.coverDegree from
      (Nat.mul_comm e m).trans (index_mul_branchExponent b i)]
  nth_rw 1 [← Nat.mod_add_div n m]
  rw [mul_add,pow_add,hExp,pow_mul z b.coverDegree,
    show z^b.coverDegree = 1 from (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow,mul_one]

/-- Every actual point over the same finite branch value is a deck
translate of the center of the chosen native branch disk. -/
theorem compactPeriod_branchFiber_deck_transitive
    (i : IncidenceIndex) (x y : X b p hp)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i))
    (hy : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) y = finiteParameterPoint (p i)) :
    ∃ n < b.coverDegree, compactPeriodPositiveDeck b p hp n x = y := by
  obtain ⟨r,hr,u,_,hUx,hProj,_,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i x hx
  obtain ⟨ζ,hζ,z,_,hY⟩ := finiteBranchDiskTranslateCovers b p hp i (half_pos hr) (half_lt_self hr)
    u hProj hUnbranched y ⟨p i,mem_ball_self (pow_pos (half_pos hr) _),hy.symm⟩
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hBase := congrArg π hY
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (schemeComplexPoints.map (compactPeriodDeckOver b p hp ζ hζ).hom (u z)) = _ at hBase
  rw [deckPoint_over b p hp ζ hζ,hProj] at hBase
  have hQ := finiteParameterPoint_injective (hBase.trans hy)
  change p i+z.val^ramificationIndex b i = p i at hQ
  have hz : z = ⟨0,mem_ball_self hr⟩ := Subtype.ext
    (eq_zero_of_pow_eq_zero (add_left_cancel (hQ.trans (add_zero _).symm)))
  have : NeZero b.coverDegree := ⟨b.coverDegree_ne_zero⟩
  obtain ⟨n,hn,hRoot⟩ := (positivePrimitiveDeckRoot_isPrimitive b).eq_pow_of_pow_eq_one hζ
  refine ⟨n,hn,?_⟩
  have hDeck : compactPeriodPositiveDeck b p hp n =
      compactPeriodDeckPointMap b p hp ζ hζ := by
    exact deckPointMap_congr_scalar b p hp _ _ hRoot
  exact (congrArg (fun d : X b p hp ⟶ X b p hp => d x) hDeck).trans
    ((congrArg (compactPeriodDeckPointMap b p hp ζ hζ : X b p hp → X b p hp)
      (hUx.symm.trans (congrArg u hz).symm)).trans hY)

/-- The exponent residue at a branch of weight two distinguishes its
two actual points. -/
theorem compactEisenstein_doubleBranch_deck_eq_iff
    (i : Fin 4) (x : X .eisenstein p hp)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) x =
      finiteParameterPoint (p (.inl i))) (n : ℕ) :
    compactPeriodPositiveDeck .eisenstein p hp n x = x ↔ Even n := by
  change compactPeriodDeckPointMap .eisenstein p hp (positivePrimitiveDeckRoot .eisenstein ^ n) _ x =
    x ↔ Even n
  rw [compactPeriodPositiveDeckPower_fixes_branch_iff .eisenstein p hp (.inl i) x hx]
  exact even_iff_two_dvd.symm

#print axioms compactPeriod_branchFiber_deck_transitive
#print axioms compactEisenstein_doubleBranch_deck_eq_iff

end

end MumfordUpstream.CyclicPeriodCompactCurve
