import CannasHarness.HW23ActualBorelLiftChoiceOnChart

/-! HW23(2c), footnote 20: choose an actual subordinate closed subdivision of
the base clock, use genuine affine singular triangles to sum the signed values,
and prove global independence of the actual singular edge lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval BigOperators

namespace CannasHarness.Smooth.HW23ActualBorelLiftChoice

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelLiftChoiceOnChart
open CannasHarness.Ch17ActualKodairaThurston

section Affine

variable {Z : Type*} [TopologicalSpace Z]

/-- The actual affine edge segment beginning at clock a and ending at b. -/
def affineLiftClock (a b : I) : C(I,I) :=
  (ktSingularClock ![a,b]).comp ktSingularEdgeParam

def affineLiftEdge (γ : C(I,Z)) (a b : I) : KTSingularSimplex Z 1 :=
  γ.comp (ktSingularClock ![a,b])

theorem affineLiftClock_range {a b : I} (hab : a ≤ b) (t : I) :
    affineLiftClock a b t ∈ Icc a b := by
  let s := ktSingularEdgeParam t
  have hs : (∑ j : Fin 2, s.val j) = 1 := s.property.2
  rw [Fin.sum_univ_two] at hs
  have hval : (affineLiftClock a b t : ℝ) = (a : ℝ)*s.val 0 + (b : ℝ)*s.val 1 := by
    change (∑ j : Fin 2, ((![a,b] : Fin 2 → I) j : ℝ)*s.val j) = _
    simp only [Fin.sum_univ_two]
    rfl
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  change (a : ℝ) ≤ (affineLiftClock a b t : ℝ) ∧ (affineLiftClock a b t : ℝ) ≤ (b : ℝ)
  rw [hval]
  constructor
  · calc
      (a : ℝ) = (a : ℝ)*(s.val 0+s.val 1) := by rw [hs,mul_one]
      _ = (a : ℝ)*s.val 0 + (a : ℝ)*s.val 1 := mul_add _ _ _
      _ ≤ (a : ℝ)*s.val 0 + (b : ℝ)*s.val 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_right hab' (s.property.1 1)) _
  · calc
      (a : ℝ)*s.val 0 + (b : ℝ)*s.val 1 ≤ (b : ℝ)*s.val 0 + (b : ℝ)*s.val 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hab' (s.property.1 0)) _
      _ = (b : ℝ)*(s.val 0+s.val 1) := (mul_add _ _ _).symm
      _ = (b : ℝ) := by rw [hs,mul_one]

theorem affineLiftEdge_is_path_segment (γ : C(I,Z)) (a b : I) :
    affineLiftEdge γ a b = (γ.comp (affineLiftClock a b)).comp ktSingularEdgeClock := by
  ext s
  have hinv : ktSingularEdgeParam (ktSingularEdgeClock s) = s := by
    change (stdSimplexEquivIcc ℝ).symm (ktSingularEdgeClock s) = s
    rw [ktSingularEdgeClock_stdEquiv,Equiv.symm_apply_apply]
  change γ (ktSingularClock ![a,b] s) =
    γ (ktSingularClock ![a,b] (ktSingularEdgeParam (ktSingularEdgeClock s)))
  rw [hinv]

theorem affineLiftEdge_repeat (γ : C(I,Z)) (a : I) :
    affineLiftEdge γ a a = ktSingularConstant 1 (γ a) := by
  ext s
  change γ (ktSingularClock ![a,a] s) = γ a
  rw [show (![a,a] : Fin 2 → I) = fun _ ↦ a by funext j; fin_cases j <;> rfl,
    ktSingularClock_const]

/-- Split a true affine edge using the true triangle with time labels a,m,b.
All signs come from its three actual cofaces (including repeated times). -/
theorem affineLiftEdge_split {K : Type*} [AddCommGroup K] (c : ActualEdgeCochain Z K)
    (hc : actualEdgeCocycle c) (γ : C(I,Z)) (a m b : I) :
    c (affineLiftEdge γ a b) = c (affineLiftEdge γ a m) + c (affineLiftEdge γ m b) := by
  let S : KTSingularSimplex Z 2 := γ.comp (ktSingularClock ![a,m,b])
  have f₀ : ktSingularFace S 0 = affineLiftEdge γ m b := by
    ext s
    change γ (ktSingularClock ![a,m,b] (ktSingularCoface 0 s)) = γ (ktSingularClock ![m,b] s)
    rw [ktSingularClock_three_face]
    rfl
  have f₁ : ktSingularFace S 1 = affineLiftEdge γ a b := by
    ext s
    change γ (ktSingularClock ![a,m,b] (ktSingularCoface 1 s)) = γ (ktSingularClock ![a,b] s)
    rw [ktSingularClock_three_face]
    rfl
  have f₂ : ktSingularFace S 2 = affineLiftEdge γ a m := by
    ext s
    change γ (ktSingularClock ![a,m,b] (ktSingularCoface 2 s)) = γ (ktSingularClock ![a,m] s)
    rw [ktSingularClock_three_face]
    rfl
  have h := hc S
  rw [f₀,f₁,f₂] at h
  calc
    _ = c (affineLiftEdge γ a m) + c (affineLiftEdge γ m b) -
      (c (affineLiftEdge γ m b) - c (affineLiftEdge γ a b) + c (affineLiftEdge γ a m)) := by abel
    _ = _ := by rw [h,sub_zero]

end Affine

section Finite

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {ι : Type*}

/-- Global choice-independence over a genuine finite subdivision of the specified
base path; each segment uses precisely the chart that covers that whole segment. -/
theorem actualNormalizedEdgeValue_eq_of_chart_cover
    (T : ι → Trivialization F p) (D : C(I × F,F)) (f₀ : F)
    (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (base : C(I,B)) (hcover : ∀ t : I, ∃ i, base t ∈ (T i).baseSet)
    (γ η : C(I,Z)) (hγ : ∀ t, p (γ t) = base t) (hη : ∀ t, p (η t) = base t)
    {K : Type*} [AddCommGroup K] (c : ActualEdgeCochain Z K) (hc : actualEdgeCocycle c)
    (hv : ∀ (e : KTSingularSimplex Z 1) (b : B), (∀ s, p (e s) = b) → c e = 0) :
    c (γ.comp ktSingularEdgeClock) = c (η.comp ktSingularEdgeClock) := by
  obtain ⟨t,ht₀,htm,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i ↦ base ⁻¹' (T i).baseSet)
    (fun i ↦ (T i).open_baseSet.preimage base.continuous)
    (fun s _ ↦ mem_iUnion.mpr (hcover s))
  have hseg (n : ℕ) : c (affineLiftEdge γ (t n) (t (n+1))) =
      c (affineLiftEdge η (t n) (t (n+1))) := by
    obtain ⟨i,hi⟩ := hsub n
    let L := affineLiftClock (t n) (t (n+1))
    have hcontain (s : I) : (base.comp L) s ∈ (T i).baseSet :=
      hi (affineLiftClock_range (htm (Nat.le_succ n)) s)
    rw [affineLiftEdge_is_path_segment γ,affineLiftEdge_is_path_segment η]
    exact movingFiberContraction_edgeValue_eq (T i) D f₀ h₀ h₁ (base.comp L) hcontain
      (γ.comp L) (η.comp L) (fun s ↦ hγ (L s)) (fun s ↦ hη (L s)) c hc hv
  have hprefix : ∀ n, c (affineLiftEdge γ (t 0) (t n)) = c (affineLiftEdge η (t 0) (t n)) := by
    intro n
    induction n with
    | zero =>
      simp only [affineLiftEdge_repeat,actualEdgeCocycle_constant c hc]
    | succ n ih =>
      rw [affineLiftEdge_split c hc γ (t 0) (t n),
        affineLiftEdge_split c hc η (t 0) (t n),ih,hseg n]
  have h := hprefix N
  rw [ht₀,hN N le_rfl] at h
  exact h

end Finite

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*}
  (opens : ι → Set (OrbitSpace G P)) (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- The value of a closed, vertically normalized native cochain is independent
of the actual singular edge lift in the actual Borel quotient. -/
theorem actualBorelNormalizedEdge_lift_choice_independent
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
    (e f : KTSingularSimplex (BorelSpace G P E) 1)
    (hSame : (actualBorelEdgeProjection G P E).comp e = (actualBorelEdgeProjection G P E).comp f)
    {K : Type*} [AddCommGroup K] (c : ActualEdgeCochain (BorelSpace G P E) K) (hc : actualEdgeCocycle c)
    (hv : ∀ (s : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ u, borelProjection G P E (s u) = b) → c s = 0) :
    c e = c f := by
  let γ := ktSingularEdgePath e
  let η := ktSingularEdgePath f
  let base := (actualBorelEdgeProjection G P E).comp γ.toContinuousMap
  have hη (t : I) : borelProjection G P E (η t) = base t :=
    (DFunLike.congr_fun hSame (ktSingularEdgeParam t)).symm
  have h := actualNormalizedEdgeValue_eq_of_chart_cover
    (fun i ↦ actualBorelTrivialization G P E (charts i)) D e₀ h₀ h₁ base
    (fun t ↦ covers (base t)) γ.toContinuousMap η.toContinuousMap (fun _ ↦ rfl) hη c hc hv
  change c (ktSingularPathEdge (ktSingularEdgePath e)) =
    c (ktSingularPathEdge (ktSingularEdgePath f)) at h
  rwa [ktSingularPathEdge_edgePath,ktSingularPathEdge_edgePath] at h

end Actual

#print axioms affineLiftClock_range
#print axioms affineLiftEdge_is_path_segment
#print axioms affineLiftEdge_split
#print axioms actualNormalizedEdgeValue_eq_of_chart_cover
#print axioms actualBorelNormalizedEdge_lift_choice_independent
end CannasHarness.Smooth.HW23ActualBorelLiftChoice
