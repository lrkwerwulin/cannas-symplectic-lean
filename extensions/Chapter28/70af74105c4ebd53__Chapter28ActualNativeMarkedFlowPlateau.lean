import CannasHarness.Chapter28ActualNativeMarkedCompactFlow
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeMarkedFlowPlateau
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativeCompactFlow
open CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension

section Common
variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q]

/-- The actual set of spatial initial points whose entire compact
trajectory segment stays in a prescribed open set is open, not
merely a point-dependent family of possibly shrinking time windows. -/
theorem isOpen_actualNativeMarkedFlowCommonDomain (F : M×ℝ→Q) (hF : Continuous F)
    (O : Set Q) (hO : IsOpen O) (J : Set ℝ) (hJ : IsCompact J) :
    IsOpen {x : M | ∀ t∈J,F (x,t)∈O} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hSub : {x}×ˢJ⊆F ⁻¹' O := by
    rintro ⟨y,t⟩ hy
    have e : y=x := mem_singleton_iff.mp hy.1
    subst y
    exact hx t hy.2
  obtain ⟨U,V,hU,_hV,hxU,hJV,hProd⟩ :=
    generalized_tube_lemma isCompact_singleton hJ (hO.preimage hF) hSub
  refine mem_of_superset (hU.mem_nhds (hxU (mem_singleton x))) ?_
  intro y hy t ht
  have h : (y,t)∈U×ˢV := ⟨hy,hJV ht⟩
  exact hProd h

omit [TopologicalSpace M] [TopologicalSpace Q] in
theorem actualNativeMarkedFlowCommonDomain_covariant
    (F : M×ℝ→Q) (f : M→M) (g : Q→Q) (O : Set Q) (J : Set ℝ)
    (h : ∀ x t,F (f x,t)=g (F (x,t))) (hO : ∀ q,g q∈O ↔ q∈O) (x : M) :
    f x∈{y : M | ∀ t∈J,F (y,t)∈O} ↔ x∈{y : M | ∀ t∈J,F (y,t)∈O} := by
  change (∀ t∈J,F (f x,t)∈O) ↔ (∀ t∈J,F (x,t)∈O)
  simp only [h,hO]
end Common

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,E×ℝ)
local instance productCharts : ChartedSpace (E×ℝ) (M×ℝ) := prodChartedSpace E M ℝ ℝ
local instance selfProductSmooth : IsManifold IT ∞ (M×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ



/-- Project the genuine native full ODE to the added literal real
clock. Its derivative is the actual cutoff evaluated on the curve. -/
theorem actualNativeMarkedCompactFlow_clock_deriv
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (F : ActualNativeCompleteFlow (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU))
    (x : M) (u t : ℝ) :
    HasDerivAt (fun s : ℝ↦(F.eval ((x,u),s)).2) (b (F.eval ((x,u),t))) t := by
  let q := F.eval ((x,u),t)
  let sp : M×ℝ→ℝ := Prod.snd
  let A : (E×ℝ)→L[ℝ]ℝ := ContinuousLinearMap.snd ℝ E ℝ
  have hA : HasMFDerivAt IT IR sp q A := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd q
  let w : E×ℝ := b q • (X q.2 q.1,(1:ℝ))
  let L : ℝ→L[ℝ](E×ℝ) := (1:ℝ→L[ℝ]ℝ).smulRight w
  have hp : HasMFDerivAt IR IT (fun s : ℝ↦F.eval ((x,u),s)) t L := F.derivative (x,u) t
  have he : A.comp L=(1:ℝ→L[ℝ]ℝ).smulRight (b q) := by
    apply ContinuousLinearMap.ext
    intro s
    change s*(b q*1)=s*b q
    rw [mul_one]
  have h : HasFDerivAt (fun s : ℝ↦(F.eval ((x,u),s)).2)
     ((1:ℝ→L[ℝ]ℝ).smulRight (b q)) t := (he ▸ hA.comp t hp).hasFDerivAt
  have h' := h.hasDerivAt
  change HasDerivAt (fun s : ℝ↦(F.eval ((x,u),s)).2) ((1:ℝ)•b q) t at h'
  simpa only [one_smul] using h'

/-- Project the genuine native full ODE to the original spatial
manifold, keeping the exact clipped clock and coefficient. -/
theorem actualNativeMarkedCompactFlow_spatial_jet
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (F : ActualNativeCompleteFlow (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU))
    (x : M) (u t : ℝ) :
    let q := F.eval ((x,u),t)
    HasMFDerivAt IR IE (fun s : ℝ↦(F.eval ((x,u),s)).1) t
      ((1:ℝ→L[ℝ]ℝ).smulRight (b q • X q.2 q.1)) := by
  let q := F.eval ((x,u),t)
  let sp : M×ℝ→M := Prod.fst
  let A : (E×ℝ)→L[ℝ]E := ContinuousLinearMap.fst ℝ E ℝ
  have hA : HasMFDerivAt IT IE sp q A := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst q
  let w : E×ℝ := b q • (X q.2 q.1,(1:ℝ))
  let L : ℝ→L[ℝ](E×ℝ) := (1:ℝ→L[ℝ]ℝ).smulRight w
  have hp : HasMFDerivAt IR IT (fun s : ℝ↦F.eval ((x,u),s)) t L := F.derivative (x,u) t
  have he : A.comp L=(1:ℝ→L[ℝ]ℝ).smulRight (b q • X q.2 q.1) := by
    apply ContinuousLinearMap.ext
    intro s
    rfl
  change HasMFDerivAt IR IE (fun s : ℝ↦(F.eval ((x,u),s)).1) t
    ((1:ℝ→L[ℝ]ℝ).smulRight (b q • X q.2 q.1))
  exact he ▸ hA.comp t hp

/-- On an actual common open plateau interval, the artificial
clock equals original signed time and the projected curve is an
actual solution of the uncut marked Moser ODE on that entire interval. -/
theorem actualNativeMarkedCompactFlow_onPlateau
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (F : ActualNativeCompleteFlow (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU))
    (x : M) (u a c : ℝ) (h0 : (0:ℝ)∈Ioo a c)
    (hOne : ∀ t∈Ioo a c,b (F.eval ((x,u),t))=1)
    (t : ℝ) (ht : t∈Ioo a c) :
    (F.eval ((x,u),t)).2=u+t ∧ F.eval ((x,u),t)∈U ∧
    HasMFDerivAt IR IE (fun s : ℝ↦(F.eval ((x,u),s)).1) t
      ((1:ℝ→L[ℝ]ℝ).smulRight (X (u+t) (F.eval ((x,u),t)).1)) := by
  let f : ℝ→ℝ := fun s↦(F.eval ((x,u),s)).2
  let g : ℝ→ℝ := fun s↦u+s
  have hf (s : ℝ) (hs : s∈Ioo a c) : HasDerivAt f 1 s := by
    have h := actualNativeMarkedCompactFlow_clock_deriv X U hU hX b hb hBU F x u s
    rw [hOne s hs] at h
    exact h
  have hg (s : ℝ) : HasDerivAt g 1 s := (hasDerivAt_id s).const_add u
  have eq0 : f 0=g 0 := by dsimp [f,g]; rw [F.zero,add_zero]
  have hEq : EqOn f g (Ioo a c) :=
    IsOpen.eqOn_of_deriv_eq isOpen_Ioo (convex_Ioo a c).isPreconnected
      (fun s hs↦(hf s hs).differentiableAt.differentiableWithinAt)
      (fun s _↦(hg s).differentiableAt.differentiableWithinAt)
      (fun s hs↦(hf s hs).deriv.trans (hg s).deriv.symm) h0 eq0
  let q := F.eval ((x,u),t)
  have hc : q.2=u+t := hEq ht
  have hK : q∈U := hBU (subset_closure (show b q≠0 from (hOne t ht).trans_ne one_ne_zero))
  have h := actualNativeMarkedCompactFlow_spatial_jet X U hU hX b hb hBU F x u t
  change HasMFDerivAt IR IE (fun s : ℝ↦(F.eval ((x,u),s)).1) t
    ((1:ℝ→L[ℝ]ℝ).smulRight (b q • X q.2 q.1)) at h
  rw [show b q=1 from hOne t ht,hc,one_smul] at h
  exact ⟨hc,hK,h⟩

end CannasHarness.Chapter28ActualNativeMarkedFlowPlateau
