import CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary
import CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualMultiplicativePhaseGlobalMomentHomeomorphism
open CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
variable {M N E I K : Type} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]

/-- The genuine arbitrary multiplicative torus transitions on one
finite relative cover can be removed, constructing a global actual
equivariant moment-preserving homeomorphism without requiring any
integral or real additive lift. The explicitly supplied local
comparisons and smooth relative overlap phase data are still needed;
this does not assert that the resulting comparison is symplectic. -/
theorem exists_actual_global_moment_homeomorphism_from_phase_cocycle
    (μ : M→E) (ν : N→E) (hμ : Continuous μ) (hν : Continuous ν)
    (hInvM : ∀ a : K→Circle,∀ x,μ (a•x)=μ x)
    (hInvN : ∀ a : K→Circle,∀ y,ν (a•y)=ν y)
    (S : Set E) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀ x,μ x∈S) (hN : ∀ y,ν y∈S)
    (U : I→Set E) (hU : ∀ i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hEquiv : ∀ i (a : K→Circle) (x : M) (hx:μ x∈U i) (hax:μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x)
    (hTrans : ∀ i j (x : M) (hi:μ x∈U i) (hj:μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N)) :
    ∃ e : M≃ₜN, (∀ x,ν (e x)=μ x) ∧ (∀ a : K→Circle,∀ x,e (a•x)=a•e x) := by
  obtain ⟨σ,hσ,hDiff⟩ := exists_actual_relative_radial_phase_coboundary S hS hConv hInt U hU hCover g hg hG
  let A (i:I) := actualMomentTargetGauge ν hν hInvN S (U i) hN (σ i) (hσ i)
  let D' : ActualMomentOpenComparisons μ ν U :=
    ⟨fun i=>(D.patch i).trans (A i),fun i x=>
      (actualMomentTargetGauge_moment ν hν hInvN S (U i) hN (σ i) (hσ i) (D.patch i x)).trans
        (D.moment i x)⟩
  have hAdj (i:I) (x:M) (hx:μ x∈U i) :
      (D'.patch i ⟨x,hx⟩:N)=(σ i (μ x))⁻¹ • (D.patch i ⟨x,hx⟩:N) := by
    change (σ i (ν (D.patch i ⟨x,hx⟩)))⁻¹ • (D.patch i ⟨x,hx⟩:N)=_
    rw [D.moment i ⟨x,hx⟩]
  have hO (i j : I) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
      (D'.patch i ⟨x,hi⟩ : N)=D'.patch j ⟨x,hj⟩ := by
    have hD := hDiff i j (μ x) ⟨⟨hM x,hi⟩,hj⟩
    rw [hAdj i x hi,hAdj j x hj,hTrans i j x hi hj,hD,←mul_smul,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one]
  have hMu (x:M) : ∃ i,μ x∈U i := mem_iUnion.mp (hCover (hM x))
  have hNu (y:N) : ∃ i,ν y∈U i := mem_iUnion.mp (hCover (hN y))
  obtain ⟨e,heM,he⟩ := actualMomentOpenComparisons_glue μ ν hμ hν U hU hMu hNu D' hO
  refine ⟨e,heM,?_⟩
  intro a x
  obtain ⟨i,hi⟩ := hMu x
  have hai : μ (a•x)∈U i := (hInvM a x).symm ▸ hi
  rw [he i (a•x) hai,he i x hi,hAdj i (a•x) hai,hAdj i x hi,hInvM a x,hEquiv i a x hi hai,
    ←mul_smul,←mul_smul,mul_comm]

end CannasHarness.Chapter28ActualMultiplicativePhaseGlobalMomentHomeomorphism
