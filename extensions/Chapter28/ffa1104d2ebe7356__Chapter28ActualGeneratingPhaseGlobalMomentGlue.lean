import CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
open CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
variable {M N E I K : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]
variable (ν : N→E) (hν : Continuous ν) (hInv : ∀ a : K→Circle,∀ y,ν (a•y)=ν y)
variable (S U : Set E) (hN : ∀ y,ν y∈S)
variable (θ : E→K→Circle) (hθ : ContinuousOn θ (S∩U))

/-- True fiberwise phase correction on the original target moment
patch, with actual inverse and actual continuity in the relative base. -/
def actualMomentTargetGauge : (ν ⁻¹' U)≃ₜ(ν ⁻¹' U) where
  toFun y := ⟨(θ (ν y))⁻¹ • (y:N),by
    change ν ((θ (ν y))⁻¹ • (y:N))∈U
    rw [hInv]
    exact y.property⟩
  invFun y := ⟨θ (ν y) • (y:N),by
    change ν (θ (ν y) • (y:N))∈U
    rw [hInv]
    exact y.property⟩
  left_inv := by
    intro y
    apply Subtype.ext
    change θ (ν ((θ (ν y))⁻¹ • (y:N))) • ((θ (ν y))⁻¹ • (y:N))=y.val
    rw [hInv,smul_inv_smul]
  right_inv := by
    intro y
    apply Subtype.ext
    change (θ (ν (θ (ν y) • (y:N))))⁻¹ • (θ (ν y) • (y:N))=y.val
    rw [hInv,inv_smul_smul]
  continuous_toFun := by
    have hC : Continuous (fun y : ν ⁻¹' U=>θ (ν y)) :=
      continuousOn_iff_continuous_restrict.mp (hθ.comp hν.continuousOn
        (by intro y hy; exact ⟨hN y,hy⟩))
    exact (hC.inv.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hC : Continuous (fun y : ν ⁻¹' U=>θ (ν y)) :=
      continuousOn_iff_continuous_restrict.mp (hθ.comp hν.continuousOn
        (by intro y hy; exact ⟨hN y,hy⟩))
    exact (hC.smul continuous_subtype_val).subtype_mk _

omit [NormedSpace ℝ E] in
theorem actualMomentTargetGauge_moment (y : ν ⁻¹' U) :
    ν (actualMomentTargetGauge ν hν hInv S U hN θ hθ y : N)=ν y :=
  hInv _ _

variable [TopologicalSpace M] [MulAction (K→Circle) M] [Fintype I]

include hν hInv hN
omit U θ hθ in
/-- Actual global equivariant moment-preserving homeomorphism from
an original finite cover and genuinely additive smooth scalar
transition potentials. This solves the gluing ONCE a real additive
normalization is supplied, not the integral cocycle obstruction and
not smooth symplectic comparison of the original manifolds. -/
theorem exists_actual_global_moment_comparison_of_generating_cocycle [FiniteDimensional ℝ E]
    (μ : M→E) (hμ : Continuous μ) (hM : ∀ x,μ x∈S)
    (hInvM : ∀ a : K→Circle,∀ x,μ (a•x)=μ x)
    (hS : IsClosed S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (L : K→((E→L[ℝ]ℝ)→L[ℝ]ℝ)) (D : ActualMomentOpenComparisons μ ν U)
    (hEquiv : ∀ i (a : K→Circle) (x:M) (hx:μ x∈U i) (hax:μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a • (D.patch i ⟨x,hx⟩:N))
    (c : I→I→E→ℝ) (hc : ∀ i j,ContDiffOn ℝ ∞ (c i j) ((S∩U i)∩U j))
    (hC : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → c k i x+c i j x=c k j x)
    (hTrans : ∀ i j (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=actualRelativeGeneratingPhase L S (c i j) (μ x) • (D.patch i ⟨x,hi⟩:N)) :
    ∃ e : M≃ₜN, (∀ x,ν (e x)=μ x) ∧ (∀ a : K→Circle,∀ x,e (a•x)=a•e x) := by
  obtain ⟨b,_hb,hCont,hPhase⟩ := exists_actual_relative_generating_phase_coboundary L
    S hS hConv hInt U hU hCover c hc hC
  let φ (i:I) := actualRelativeGeneratingPhase L S (b i)
  let A (i:I) := actualMomentTargetGauge ν hν hInv S (U i) hN (φ i) (hCont i)
  let D' : ActualMomentOpenComparisons μ ν U :=
    ⟨fun i=>(D.patch i).trans (A i),fun i x=>
      (actualMomentTargetGauge_moment ν hν hInv S (U i) hN (φ i) (hCont i) (D.patch i x)).trans
        (D.moment i x)⟩
  have hAdj (i:I) (x:M) (hx:μ x∈U i) :
      (D'.patch i ⟨x,hx⟩:N)=(φ i (μ x))⁻¹ • (D.patch i ⟨x,hx⟩:N) := by
    change (φ i (ν (D.patch i ⟨x,hx⟩)))⁻¹ • (D.patch i ⟨x,hx⟩:N)=_
    rw [D.moment i ⟨x,hx⟩]
  have hO (i j : I) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
      (D'.patch i ⟨x,hi⟩ : N)=D'.patch j ⟨x,hj⟩ := by
    have hP : φ j (μ x)=φ i (μ x)*actualRelativeGeneratingPhase L S (c i j) (μ x) :=
      hPhase i j (μ x) ⟨⟨hM x,hi⟩,hj⟩
    rw [hAdj i x hi,hAdj j x hj,hTrans i j x hi hj,hP,←mul_smul,
      mul_comm (φ i (μ x)),mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have hMu (x:M) : ∃ i,μ x∈U i := mem_iUnion.mp (hCover (hM x))
  have hNu (y:N) : ∃ i,ν y∈U i := mem_iUnion.mp (hCover (hN y))
  obtain ⟨e,heM,he⟩ := actualMomentOpenComparisons_glue μ ν hμ hν U hU hMu hNu D' hO
  refine ⟨e,heM,?_⟩
  intro a x
  obtain ⟨i,hi⟩ := hMu x
  have hai : μ (a•x)∈U i := (hInvM a x).symm ▸ hi
  rw [he i (a•x) hai,he i x hi,hAdj i (a•x) hai,hAdj i x hi,hInvM a x,hEquiv i a x hi hai,
    ←mul_smul,←mul_smul,mul_comm]

end CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
