import CannasHarness.Chapter11HoferNativeNormalizedAffineBubbleLimit
import CannasHarness.Chapter11HoferNativeAffineBubbleRadiusExhaustion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Audit
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => (ℝ×ℝ)
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem native_hofer_affine_cutoff_budget_raw (α : Form E M 1) (hα : α.IsSmooth)
    (u : P→M) (a : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (b : P) (r s : ℝ) (hr : 0<r) :
    actualOpenDomainHoferEnergy α (fun w : P=>u (b+r • w)) (fun w=>a (b+r • w)-s)
      {w : P|b+r • w∈U}=actualOpenDomainHoferEnergy α u a U :=
  actual_native_bubble_affine_hofer_energy_eq α hα u a hU hu ha b r s hr

theorem native_hofer_affine_closed_ball_exhaustion_raw
    (U : ℕ→Set P) (b : ℕ→P) (r δ : ℕ→ℝ)
    (hr : ∀ n,0<r n) (hBall : ∀ n,ball (b n) (δ n)⊆U n)
    (hRatio : Tendsto (fun n=>δ n/r n) atTop atTop) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w∈closedBall (0:P) L,b n+r n • w∈U n :=
  native_affine_bubble_contains_every_closed_ball U b r δ hr hBall hRatio L

theorem native_hofer_normalized_affine_finite_energy_plane_raw
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (U : ℕ→Set P) (hU : ∀ n,IsOpen (U n)) (b : ℕ→P) (r δ s : ℕ→ℝ)
    (hr : ∀ n,0<r n) (hBall : ∀ n,ball (b n) (δ n)⊆U n)
    (hRatio : Tendsto (fun n=>δ n/r n) atTop atTop)
    (uₙ : ℕ→P→M) (aₙ : ℕ→P→ℝ) (u : P→M) (a : P→ℝ)
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hCRₙ : ∀ n w, w∈U n→CylindricalCRAt α R (J (uₙ n w)) (uₙ n) (aₙ n) w)
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hA : ∀ z : P,Tendsto (fun n=>aₙ n (b n+r n • z)-s n) atTop (𝓝 (a z)))
    (hD : ∀ z v : P,Tendsto
      (fun n=>fderiv ℝ (fun w : P=>aₙ n (b n+r n • w)-s n) z v) atTop (𝓝 (fderiv ℝ a z v)))
    (hU' : ∀ z v : P,Tendsto (fun n=>
      (⟨uₙ n (b n+r n • z),mfderiv IP IE (fun w : P=>uₙ n (b n+r n • w)) z v⟩ : TB))
      atTop (𝓝 (⟨u z,mfderiv IP IE u z v⟩ : TB)))
    (z v : P) (speed : TB→ℝ) (hSpeed : Continuous speed)
    (hZero : ∀ p : M,speed (⟨p,0⟩ : TB)=0)
    (hN : Tendsto (fun n=>
      ‖fderiv ℝ (fun w : P=>aₙ n (b n+r n • w)-s n) z v‖+
      speed (⟨uₙ n (b n+r n • z),mfderiv IP IE (fun w : P=>uₙ n (b n+r n • w)) z v⟩ : TB))
      atTop (𝓝 1))
    (K : ℝ≥0∞) (hK : K<(∞:ℝ≥0∞))
    (hBudget : ∀ n,actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)≤K) :
    ∃ F : NativeWholePlaneCRMap α R (fun p w=>J p w),
      (∀ z : P,F.u z=u z ∧ F.a z=a z) ∧
      (∃ x y : P,(F.a x,F.u x)≠(F.a y,F.u y)) ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)≤K ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞:ℝ≥0∞) := by
  have hEx := native_affine_bubble_pointwise_exhaustion U b r δ hr hBall hRatio
  obtain ⟨F,hu',ha',hNC,hE,hFin⟩ := actual_native_normalized_affine_bubble_whole_plane α hα R J hJC
    U hU b r s hr hEx huₙ haₙ hCRₙ hu ha ⟨hA,hD,hU'⟩ z v speed hSpeed hZero hN K hK hBudget
  exact ⟨F,fun w=>⟨congrFun hu' w,congrFun ha' w⟩,hNC,hE,hFin⟩

#print axioms native_hofer_affine_cutoff_budget_raw
#print axioms native_hofer_affine_closed_ball_exhaustion_raw
#print axioms native_hofer_normalized_affine_finite_energy_plane_raw
end CannasHarness.Smooth.Audit
