import CannasHarness.Chapter11HoferNativeCountableClosedWindowsSelection

/-! A single compatible map and true derivative on countably many
closed windows. Limits on any overlap are equal because the same
actual original subsequence converges pointwise there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W

structure NativeHoferCRCountableActualClosedWindowLimit
    (p : ℕ→P) (r : ℕ→ℝ) (K : ℕ→Set W) (N : ℕ→NNReal)
    (f : ℕ→P→W) (σ : ℕ→ℕ) (g : P→W) (D : P→L) : Prop where
  original_subsequence : StrictMono σ
  every_window : ∀ n,NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) f σ g D
  true_derivative : ∀ z∈⋃ n,ball (p n) (r n),HasFDerivAt g (D z) z
  actual_c1 : ContDiffOn ℝ 1 g (⋃ n,ball (p n) (r n))

theorem actual_native_hofer_glue_every_closed_window_of_one_actual_subsequence
    (f : ℕ→P→W) (p : ℕ→P) (r : ℕ→ℝ) (K : ℕ→Set W) (N : ℕ→NNReal)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hLocal : ∀ n,∃ (g : P→W) (D : P→L),NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) f σ g D) :
    ∃ (g : P→W) (D : P→L),NativeHoferCRCountableActualClosedWindowLimit p r K N f σ g D := by
  classical
  choose G J h using hLocal
  let S := fun n=>closedBall (p n) (r n)
  let pick : P→ℕ := fun z=>if hz : ∃ n,z∈S n then Classical.choose hz else 0
  let g := fun z=>G (pick z) z
  let D := fun z=>J (pick z) z
  have hp (n : ℕ) (z : P) (hz : z∈S n) : z∈S (pick z) := by
    have he : ∃ i,z∈S i := ⟨n,hz⟩
    simpa only [pick,dif_pos he] using Classical.choose_spec he
  have hG (n : ℕ) : EqOn g (G n) (S n) := fun z hz=>
    tendsto_nhds_unique ((h (pick z)).values_uniform.tendsto_at (hp n z hz)) ((h n).values_uniform.tendsto_at hz)
  have hD (n : ℕ) : EqOn D (J n) (S n) := fun z hz=>
    tendsto_nhds_unique ((h (pick z)).derivatives_uniform.tendsto_at (hp n z hz)) ((h n).derivatives_uniform.tendsto_at hz)
  have hw (n : ℕ) : NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) f σ g D := by
    have hOld := h n
    refine ⟨hσ,hOld.values_continuous.congr (hG n),hOld.derivatives_continuous.congr (hD n),
      ?_,?_,hOld.values_uniform.congr_right (fun z hz=>(hG n hz).symm),
      hOld.derivatives_uniform.congr_right (fun z hz=>(hD n hz).symm),?_,
      hOld.c1.congr (fun z hz=>hG n (ball_subset_closedBall hz))⟩
    · intro z hz
      rw [hG n hz]
      exact hOld.values_in_range hz
    · intro z hz
      rw [hD n hz]
      exact hOld.derivatives_bounded z hz
    · intro z hz
      rw [hD n (ball_subset_closedBall hz)]
      have hN : ∀ᶠ w in 𝓝 z,w∈ball (p n) (r n) := isOpen_ball.mem_nhds hz
      have hEq : g=ᶠ[𝓝 z] G n := hN.mono (fun w hw=>hG n (ball_subset_closedBall hw))
      exact (hOld.has_derivative z hz).congr_of_eventuallyEq hEq
  refine ⟨g,D,hσ,hw,?_,?_⟩
  · intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact (hw n).has_derivative z hn
  · exact (contDiffOn_iUnion_iff_of_isOpen (fun _=>isOpen_ball)).mpr (fun n=>(hw n).c1)

theorem NativeHoferCRCountableActualClosedWindowLimit.original_fixed_coefficient_CR_on_union
    {p : ℕ→P} {r : ℕ→ℝ} {K : ℕ→Set W} {N : ℕ→NNReal}
    {v : ℕ→P→W} {σ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRCountableActualClosedWindowLimit p r K N
      (fun k=>nativeHoferEvenOddExtension (v k)) σ g D)
    (hp : ∀ n,(p n).1=0)
    (hRange : ∀ n k,MapsTo (nativeHoferEvenOddExtension (v k)) (closedBall (p n) (r n)) (K n))
    (B : W→O) {T : Set W} (hT : IsOpen T) (hK : ∀ n,K n⊆T) (hB : ContinuousOn B T)
    (hCR : ∀ k z,z∈⋃ n,ball (p n) (r n)→
       fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
         nativeHoferCRSharedReflectedCoefficient B (v k) z
           (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    ∀ z∈⋃ n,ball (p n) (r n),
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS) := by
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  exact (h.every_window n).original_CR_of_fixed_target_coefficient (hp n) (hRange n)
    B hT (hK n) hB (fun k w hw=>hCR k w (mem_iUnion.mpr ⟨n,hw⟩)) z hn

#print axioms actual_native_hofer_glue_every_closed_window_of_one_actual_subsequence
#print axioms NativeHoferCRCountableActualClosedWindowLimit.original_fixed_coefficient_CR_on_union
end CannasHarness.Smooth.Ch11HoferNativeBoundary
