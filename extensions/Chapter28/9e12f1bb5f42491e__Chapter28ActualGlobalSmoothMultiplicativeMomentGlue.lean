import CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 27500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary

section CompatibleGlue
variable {EM EN HM HN M N B I : Type}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HM] [TopologicalSpace HN] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace HM M] [ChartedSpace HN N] [TopologicalSpace B]
variable (IM : ModelWithCorners ℝ EM HM) (IN : ModelWithCorners ℝ EN HN)

/-- On the same genuine original manifolds, smooth inverse maps glue
from compatible actual open comparison patches. -/
theorem actualMomentOpenComparisons_glue_native_diffeomorph
    (μ : M→B) (ν : N→B) (hμ : Continuous μ) (hν : Continuous ν)
    (U : I→Set B) (hU : ∀i,IsOpen (U i))
    (hM : ∀ x,∃ i,μ x∈U i) (hN : ∀ y,∃ i,ν y∈U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hF : ∀i,let V : TopologicalSpace.Opens M := ⟨μ ⁻¹' U i,(hU i).preimage hμ⟩
      ContMDiff IM IN ∞ (fun x:V=>(D.patch i x:N)))
    (hG : ∀i,let V : TopologicalSpace.Opens N := ⟨ν ⁻¹' U i,(hU i).preimage hν⟩
      ContMDiff IN IM ∞ (fun y:V=>((D.patch i).symm y:M)))
    (hO : ∀ i j (x:M) (hi:μ x∈U i) (hj:μ x∈U j),
      (D.patch i ⟨x,hi⟩:N)=D.patch j ⟨x,hj⟩) :
    ∃ e : Diffeomorph IM IN M N ∞, (∀ x,ν (e x)=μ x) ∧
      ∀ i (x:M) (hx:μ x∈U i),e x=(D.patch i ⟨x,hx⟩:N) := by
  obtain ⟨e,he,heF⟩ := actualMomentOpenComparisons_glue μ ν hμ hν U hU hM hN D hO
  have heG (i:I) (y:N) (hy:ν y∈U i) : e.symm y=((D.patch i).symm ⟨y,hy⟩:M) := by
    apply e.injective
    rw [e.apply_symm_apply,heF i _ ((D.symm_moment i ⟨y,hy⟩).symm ▸ hy)]
    change y=(D.patch i ((D.patch i).symm ⟨y,hy⟩)).val
    exact (congrArg Subtype.val ((D.patch i).apply_symm_apply ⟨y,hy⟩)).symm
  have hf : ContMDiff IM IN ∞ e := by
    intro x
    obtain ⟨i,hi⟩ := hM x
    let V : TopologicalSpace.Opens M := ⟨μ ⁻¹' U i,(hU i).preimage hμ⟩
    let v : V := ⟨x,hi⟩
    have hh : (fun x:V=>e x)=(fun x:V=>(D.patch i x:N)) :=
      funext fun x=>heF i x.val x.property
    have hloc : ContMDiff IM IN ∞ (fun x:V=>e x) := by
      rw [hh]
      exact hF i
    exact (contMDiffAt_subtype_iff (x:=v)).mp (hloc v)
  have hg : ContMDiff IN IM ∞ e.symm := by
    intro y
    obtain ⟨i,hi⟩ := hN y
    let V : TopologicalSpace.Opens N := ⟨ν ⁻¹' U i,(hU i).preimage hν⟩
    let v : V := ⟨y,hi⟩
    have hh : (fun y:V=>e.symm y)=(fun y:V=>((D.patch i).symm y:M)) :=
      funext fun y=>heG i y.val y.property
    have hloc : ContMDiff IN IM ∞ (fun y:V=>e.symm y) := by
      rw [hh]
      exact hG i
    exact (contMDiffAt_subtype_iff (x:=v)).mp (hloc v)
  exact ⟨⟨e.toEquiv,hf,hg⟩,he,heF⟩
end CompatibleGlue

variable {EM EN HM HN M N E I K : Type}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HM] [TopologicalSpace HN] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace HM M] [ChartedSpace HN N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype K]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]
variable (IM : ModelWithCorners ℝ EM HM) (IN : ModelWithCorners ℝ EN HN) [IsManifold IN ∞ N]

/-- Actual GLOBAL native equivariant moment-preserving diffeomorphism
from genuine original local comparisons and arbitrarily given genuine
smooth multiplicative phase transitions on the same compact convex
base. No additive lifts, smooth cochain, derivative transports or
global map are given as input. This is not yet a symplectomorphism. -/
theorem exists_actual_global_native_moment_diffeomorphism_from_phase_cocycle
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (𝓘(ℝ,CircleProductModel K).prod IN) IN ∞ (fun p : (K→Circle)×N=>p.1•p.2))
    (μ : M→E) (ν : N→E) (hμ : ContMDiff IM 𝓘(ℝ,E) ∞ μ) (hν : ContMDiff IN 𝓘(ℝ,E) ∞ ν)
    (hInvM : ∀ a : K→Circle,∀ x,μ (a•x)=μ x)
    (hInvN : ∀ a : K→Circle,∀ y,ν (a•y)=ν y)
    (S : Set E) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀ x,μ x∈S) (hN : ∀ y,ν y∈S)
    (U : I→Set E) (hU : ∀ i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hLocalF : ∀i,ContMDiff IM IN ∞
      (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)))
    (hLocalG : ∀i,ContMDiff IN IM ∞
      (fun y:actualNativeMomentOpen ν hν.continuous (U i) (hU i)=>((D.patch i).symm y:M)))
    (hEquiv : ∀ i (a : K→Circle) (x:M) (hx:μ x∈U i) (hax:μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x)
    (hTrans : ∀ i j (x : M) (hi:μ x∈U i) (hj:μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N)) :
    ∃ e : Diffeomorph IM IN M N ∞, (∀ x,ν (e x)=μ x) ∧ (∀ a : K→Circle,∀ x,e (a•x)=a•e x) := by
  obtain ⟨τ,hτ,hDiff⟩ := exists_actual_smooth_phase_coboundary S hS hConv hInt U hU hCover g hg hG
  let V (i:I) := actualNativeMomentOpen μ hμ.continuous (U i) (hU i)
  let W (i:I) := actualNativeMomentOpen ν hν.continuous (U i) (hU i)
  have hC (i:I) := actualRelativeCircleProductPhase_continuousOn (τ i) (S∩U i) (hτ i)
  let A (i:I) : W i≃ₜW i := actualMomentTargetGauge ν hν.continuous hInvN S (U i) hN (τ i) (hC i)
  let D' : ActualMomentOpenComparisons μ ν U :=
    ⟨fun i=>(D.patch i).trans (A i),fun i x=>
      (actualMomentTargetGauge_moment ν hν.continuous hInvN S (U i) hN (τ i) (hC i) (D.patch i x)).trans
        (D.moment i x)⟩
  have hgauge (i:I) : ContMDiff IN IN ∞ (A i) ∧ ContMDiff IN IN ∞ (A i).symm :=
    actualNativeRelativeMomentTargetGauge_smooth IN hAct ν hν hInvN S (U i) (hU i) hN (τ i) (hτ i)
  have hDF (i:I) : ContMDiff IM IN ∞ (fun x:V i=>(D'.patch i x:N)) := by
    let eD (x:V i) : W i := D.patch i x
    have he : ContMDiff IM IN ∞ eD :=
      (ContMDiff.subtypeVal_comp_iff (W i) eD).mp (hLocalF i)
    exact contMDiff_subtype_val.comp ((hgauge i).1.comp he)
  have hDG (i:I) : ContMDiff IN IM ∞ (fun y:W i=>((D'.patch i).symm y:M)) := by
    let eD (y:W i) : V i := (D.patch i).symm y
    have he : ContMDiff IN IM ∞ eD :=
      (ContMDiff.subtypeVal_comp_iff (V i) eD).mp (hLocalG i)
    exact contMDiff_subtype_val.comp (he.comp (hgauge i).2)
  have hAdj (i:I) (x:M) (hx:μ x∈U i) :
      (D'.patch i ⟨x,hx⟩:N)=(τ i (μ x))⁻¹ • (D.patch i ⟨x,hx⟩:N) := by
    change (τ i (ν (D.patch i ⟨x,hx⟩)))⁻¹ • (D.patch i ⟨x,hx⟩:N)=_
    rw [D.moment i ⟨x,hx⟩]
  have hO (i j : I) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
      (D'.patch i ⟨x,hi⟩ : N)=D'.patch j ⟨x,hj⟩ := by
    have hD := hDiff i j (μ x) ⟨⟨hM x,hi⟩,hj⟩
    rw [hAdj i x hi,hAdj j x hj,hTrans i j x hi hj,hD,←mul_smul,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one]
  have hMu (x:M) : ∃ i,μ x∈U i := mem_iUnion.mp (hCover (hM x))
  have hNu (y:N) : ∃ i,ν y∈U i := mem_iUnion.mp (hCover (hN y))
  obtain ⟨e,heM,he⟩ := actualMomentOpenComparisons_glue_native_diffeomorph IM IN μ ν hμ.continuous
    hν.continuous U hU hMu hNu D' hDF hDG hO
  refine ⟨e,heM,?_⟩
  intro a x
  obtain ⟨i,hi⟩ := hMu x
  have hai : μ (a•x)∈U i := (hInvM a x).symm ▸ hi
  rw [he i (a•x) hai,he i x hi,hAdj i (a•x) hai,hAdj i x hi,hInvM a x,hEquiv i a x hi hai,
    ←mul_smul,←mul_smul,mul_comm]

end CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
