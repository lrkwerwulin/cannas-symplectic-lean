import CannasHarness.Chapter27ActualHW21CodimOneRestriction

/-! The author's exact ineffective-moment-map hypothesis is real constant
linear dependence of the differential one-forms of its original
coordinate components. Assemble the rank-(m−1) restriction on the same
M, its actual moment map, and equality of the complete action image. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27HW21Ineffective
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "C" => (D →L[ℝ] ℝ)
local instance hw21RankDropAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21RankDropAxisAtlas (j : K) :
    ChartedSpace (CircleProductModel (HW21OffAxis j)) (HW21OffAxis j → Circle) :=
  standardCircleProductChartedSpace (HW21OffAxis j)

/-- Original coordinate component in the literal period-one basis. -/
def hw21OriginalMomentComponent (μ : M → C) (i : K) (p : M) : ℝ :=
  μ p (actualStockPeriodExponentialJet (Pi.single i (1:ℝ)))

theorem hw21NativeCovector_periodPairing (ℓ : C) (x : K → ℝ) :
    ℓ (actualStockPeriodExponentialJet x) =
      ∑ i, x i * ℓ (actualStockPeriodExponentialJet (Pi.single i (1:ℝ))) := by
  let L := ℓ.comp (actualStockPeriodExponentialJet (K := K))
  have he (i : K) : Pi.single i (x i) = x i • Pi.single i (1:ℝ) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change L x = ∑ i, x i * L (Pi.single i (1:ℝ))
  calc
    L x = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i (x i)) := map_sum L ..
    _ = _ := by simp only [he,map_smul,smul_eq_mul]

/-- The native derivative with its vector-model target written literally. -/
def hw21OriginalMomentDerivative (μ : M → C) (p : M) : E →L[ℝ] C :=
  mfderiv IM 𝓘(ℝ,C) μ p

omit [DecidableEq K] in
/-- Differentiate the original covector-valued map before evaluating it.
The equality is on the original tangent fiber. -/
theorem hw21MomentDirection_diffEval
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (X : D) (p : M) (u : E) :
    (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) u =
      (hw21OriginalMomentDerivative (E := E) μ p u) X := by
  let L : C →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hL : HasMFDerivAt 𝓘(ℝ,C) IR L (μ p) L := L.hasFDerivAt.hasMFDerivAt
  have hM := (hμ.smooth.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h := (hL.comp p hM).mfderiv
  exact DFunLike.congr_fun h u

/-- Native differential one-forms combine with the textbook scalar
coefficients, without choosing a tangent basis of the original M. -/
theorem hw21MomentDirection_diffCoordinates
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (x : K → ℝ) (p : M) :
    (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) =
      ∑ i, x i • (mfderiv IM IR (hw21OriginalMomentComponent μ i) p : E →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [hw21MomentDirection_diffEval ψ w μ hμ]
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  let d : K → E →L[ℝ] ℝ := fun i => mfderiv IM IR (hw21OriginalMomentComponent μ i) p
  change (hw21OriginalMomentDerivative (E := E) μ p u) (actualStockPeriodExponentialJet x) =
     L (∑ i, x i • d i)
  rw [hw21NativeCovector_periodPairing,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heval : L (d i) =
      (hw21OriginalMomentDerivative (E := E) μ p u) (actualStockPeriodExponentialJet (Pi.single i (1:ℝ))) :=
    hw21MomentDirection_diffEval ψ w μ hμ (actualStockPeriodExponentialJet (Pi.single i (1:ℝ))) p u
  rw [map_smul,heval,smul_eq_mul]

/-- Full data of the actual original action after deleting one group
direction, not a changed symplectic manifold or only a projected image. -/
structure HW21OriginalRankDrop (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → C) (j : K) : Prop where
  rank : Module.finrank ℝ (CircleProductModel (HW21OffAxis j)) = Fintype.card K - 1
  subgroup_exact : Set.range (hw21OffAxisEmbedding j) = {g : T | g j = 1}
  closedEmbedding : Topology.IsClosedEmbedding (hw21OffAxisEmbedding j)
  smooth : ContMDiff 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) IT ∞ (hw21OffAxisEmbedding j)
  immersion : ∀ z : HW21OffAxis j → Circle,
    Injective (mfderiv 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) IT (hw21OffAxisEmbedding j) z)
  same_action_image : Set.range (hw21OffAxisAction ψ j).action = Set.range ψ.action
  preserves_original_form : (hw21OffAxisAction ψ j).IsSymplectic w
  actual_moment : IsMomentMap (hw21OffAxisAction ψ j) w (hw21OffAxisMoment μ j)
  actual_moment_period : ∀ (p : M) (a : HW21OffAxis j → ℝ),
    hw21OffAxisMoment μ j p (actualStockPeriodExponentialJet a) =
      μ p (actualStockPeriodExponentialJet (hw21OffAxisRealExtend j a))

variable [T2Space M]

/-- The actual rank-(m−1) subtorus with the same action transformations
on M, from the literal linear dependence in Homework 21 (4). -/
theorem hw21OriginalMomentIneffective_rankDrop
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (μ : M → C)
    (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    (h : ∃ x : K → ℝ, x ≠ 0 ∧ ∀ p : M,
      ((∑ i : K, x i • (mfderiv IM IR (hw21OriginalMomentComponent μ i) p : E →L[ℝ] ℝ)) :
        E →L[ℝ] ℝ) = 0) :
    ∃ (k : K → ℤ) (j : K), k j ≠ 0 ∧
      (∀ (z : Circle) (p : M), ψ.action (fun i => z ^ (k i)) p = p) ∧ HW21OriginalRankDrop ψ w μ j := by
  classical
  obtain ⟨x,hx,hd⟩ := h
  let X := actualStockPeriodExponentialJet x
  have hX : X ≠ 0 := by
    intro h0
    apply hx
    apply (actualStockPeriodExponentialJet_bijective (K := K)).1
    exact h0.trans (map_zero _).symm
  have hzero (p : M) : (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0 :=
    (hw21MomentDirection_diffCoordinates ψ w μ hμ x p).trans (hd p)
  obtain ⟨k,hk,hFix⟩ := hw21ActualIneffectiveMoment_integralCircle ψ w μ hμ X hX hzero
  have hP : ∃ j : K, k j ≠ 0 := by
    by_contra! hn
    exact hk (funext hn)
  obtain ⟨j,hj⟩ := hP
  have hH := hw21OffAxisAction_hamiltonian ψ w μ hψ hμ j
  exact ⟨k,j,hj,hFix,⟨hw21OffAxis_nativeRank j,hw21OffAxisEmbedding_range j,
    hw21OffAxisEmbedding_closedEmbedding j,hw21OffAxisEmbedding_smooth j,hw21OffAxisEmbedding_immersion j,
    hw21OffAxisAction_sameImage ψ k j hj hFix,hH.1,hH.2,hw21OffAxisMoment_period μ j⟩⟩

#print axioms hw21NativeCovector_periodPairing
#print axioms hw21MomentDirection_diffCoordinates
#print axioms hw21OriginalMomentIneffective_rankDrop
end CannasHarness.Smooth.Ch27HW21Ineffective
