import CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization
import CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
open CannasHarness.Chapter28ActualFiniteRelativePhaseSampling
open CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization
open CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K]

/-- Smooth actual refinement of a continuous relative torus cochain:
sample the original phase at finitely many actual centers, transport
their UNIT values with the true transitions, average in the actual
complex coordinate, and normalize. The average is genuinely nonzero
and the same full original multiplicative transition is preserved. -/
theorem exists_actual_smooth_phase_coboundary_of_continuous
    (S : Set E) (hS : IsCompact S) (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃i,U i)
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x)
    (σ : I→E→K→Circle) (hσ : ∀i,ContinuousOn (σ i) (S∩U i))
    (hC : ∀ i j x,x∈(S∩U i)∩U j→σ j x=g i j x*σ i x) :
    ∃ τ : I→E→K→Circle,
      (∀ i l,ContDiffOn ℝ ∞ (fun x=>(τ i x l:ℂ)) (S∩U i)) ∧
      (∀ i j x,x∈(S∩U i)∩U j→τ j x=g i j x*τ i x) := by
  classical
  obtain ⟨F,mark,W,hW,_hW0,hSub,hRef,hOsc⟩ := exists_finite_actual_relative_phase_sampling
    S hS U hU hCover σ hσ (1/2) (by norm_num)
  obtain ⟨ρ⟩ := exists_actual_finite_moment_patch_weights S hS.isClosed (fun a:↥F=>W a.val)
      (fun a=>hW a.val) hRef
  let z (i:I) (x:E) (l:K) : ℂ :=
    ∑ a : ↥F,ρ.weight a x • ((g (mark a.val) i x l:ℂ)*(σ (mark a.val) a.val.val l:ℂ))
  have hZsmooth (i:I) (l:K) : ContDiffOn ℝ ∞ (fun x=>z i x l) (S∩U i) := by
    apply ContDiffOn.sum
    intro a _ha
    exact actualRelativeWeightedOverlapTerm_smooth (ρ.weight a) (ρ.smooth a)
      ((ρ.subordinate a).trans (hSub a.val)) (hU (mark a.val))
      (fun x=>(g (mark a.val) i x l:ℂ)*(σ (mark a.val) a.val.val l:ℂ))
      ((hg (mark a.val) i l).mul contDiff_const.contDiffOn)
  have hZ (i:I) (l:K) (x:E) (hx:x∈S∩U i) : z i x l≠0 := by
    apply actualFiniteComplexAverage_ne_zero (fun a : ↥F=>ρ.weight a x)
      (fun a : ↥F=>(g (mark a.val) i x l:ℂ)*(σ (mark a.val) a.val.val l:ℂ)) (σ i x l)
      (fun a=>ρ.nonneg a x) (ρ.one_on x hx.1)
    intro a hne
    have hIn : x∈W a.val := by
      by_contra! hn
      exact hne (ρ.eq_zero_off_patch a hn)
    have hC' : (σ i x l:ℂ)=(g (mark a.val) i x l:ℂ)*(σ (mark a.val) x l:ℂ) := by
      have hh := congrFun (hC (mark a.val) i x ⟨⟨hx.1,hSub a.val hIn⟩,hx.2⟩) l
      simpa only [Pi.mul_apply,Circle.coe_mul] using congrArg (fun c:Circle=>(c:ℂ)) hh
    rw [hC',←mul_sub,norm_mul,Circle.norm_coe,one_mul,norm_sub_rev]
    exact (hOsc a.val x ⟨hx.1,hIn⟩ l).le
  have hZmul (i j:I) (l:K) (x:E) (hx:x∈(S∩U i)∩U j) :
      z j x l=(g i j x l:ℂ)*z i x l := by
    dsimp only [z]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _ha
    by_cases hIn : x∈W a.val
    · have hG' : (g (mark a.val) i x l:ℂ)*(g i j x l:ℂ)=(g (mark a.val) j x l:ℂ) := by
        have hh := congrFun (hG (mark a.val) i j x hx.1.1 (hSub a.val hIn) hx.1.2 hx.2) l
        simpa only [Pi.mul_apply,Circle.coe_mul] using congrArg (fun c:Circle=>(c:ℂ)) hh
      rw [←hG']
      simp only [Algebra.smul_def]
      ring
    · have hW0 := ρ.eq_zero_off_patch a hIn
      rw [hW0,zero_smul,zero_smul,mul_zero]
  refine ⟨fun i x l=>actualComplexNormalizeToCircle (z i x l),?_,?_⟩
  · intro i l
    exact actualComplexNormalizeToCircle_within_smooth (S∩U i) (fun x=>z i x l) (hZsmooth i l) (hZ i l)
  · intro i j x hx
    funext l
    change actualComplexNormalizeToCircle (z j x l)=g i j x l*actualComplexNormalizeToCircle (z i x l)
    rw [hZmul i j l x hx,actualComplexNormalizeToCircle_unit_mul _ _ (hZ i l x hx.1)]

/-- The arbitrary native relative-smooth phase cocycle has an actual
within-C∞ cochain; unlike the earlier radial result this conclusion is
strong enough for smooth coordinate gauges. Neither real additive lift
nor an ambient extension by smoothness is introduced. -/
theorem exists_actual_smooth_phase_coboundary [Fintype I]
    (S : Set E) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃i,U i)
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x) :
    ∃ τ : I→E→K→Circle,
      (∀ i l,ContDiffOn ℝ ∞ (fun x=>(τ i x l:ℂ)) (S∩U i)) ∧
      (∀ i j x,x∈(S∩U i)∩U j→τ j x=g i j x*τ i x) := by
  obtain ⟨σ,hσ,hC⟩ := exists_actual_relative_radial_phase_coboundary S hS hConv hInt U hU hCover g hg hG
  exact exists_actual_smooth_phase_coboundary_of_continuous S hS U hU hCover g hg hG σ hσ hC

end CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary
