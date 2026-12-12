import CannasHarness.Chapter11HoferNativeCountableDiagonals

/-! Iterate the verified local extraction on actual subsequences and
take one diagonal. Every selected closed disk has simultaneous
uniform values and true first derivatives along that same diagonal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W

theorem native_hofer_actual_countable_one_subsequence_of_every_refinement
    (f : ℕ→P→W) (p : ℕ→P) (r : ℕ→ℝ) (K : ℕ→Set W) (N : ℕ→NNReal)
    (hExtract : ∀ n (s : ℕ→ℕ),StrictMono s→∃ (t : ℕ→ℕ) (g : P→W) (D : P→L),
      NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) (f∘s) t g D) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∀ n,∃ (g : P→W) (D : P→L),
      NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) f σ g D := by
  classical
  choose τ G D h using hExtract
  let Ind := {s : ℕ→ℕ // StrictMono s}
  let base : Ind := ⟨id,strictMono_id⟩
  let next (n : ℕ) (s : Ind) : Ind :=
    ⟨s.1∘τ n s.1 s.2,s.2.comp (h n s.1 s.2).strict_subsequence⟩
  let before : ℕ→Ind := fun n=>Nat.rec base next n
  let s : ℕ→ℕ→ℕ := fun n=>(before (n+1)).1
  let t : ℕ→ℕ→ℕ := fun n=>τ (n+1) (before (n+1)).1 (before (n+1)).2
  have hs (n : ℕ) : StrictMono (s n) := (before (n+1)).2
  have ht (n : ℕ) : StrictMono (t n) := (h (n+1) (before (n+1)).1 (before (n+1)).2).strict_subsequence
  have hStep (n : ℕ) : s (n+1)=s n∘t n := rfl
  let σ := fun j=>s j j
  obtain ⟨hσ,hU⟩ := native_hofer_nested_actual_subsequences_strict_diagonal s t hs ht hStep
  refine ⟨σ,hσ,?_⟩
  intro n
  let a := before n
  let g := G n a.1 a.2
  let J := D n a.1 a.2
  have hl : NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) (f∘a.1) (τ n a.1 a.2) g J :=
    h n a.1 a.2
  obtain ⟨u,hu,he⟩ := hU n
  have hV : TendstoUniformlyOn (fun k=>f (s n k)) g atTop (closedBall (p n) (r n)) := hl.values_uniform
  have hJ : TendstoUniformlyOn (fun k=>fderiv ℝ (f (s n k))) J atTop (closedBall (p n) (r n)) :=
    hl.derivatives_uniform
  refine ⟨g,J,hσ,hl.values_continuous,hl.derivatives_continuous,hl.values_in_range,hl.derivatives_bounded,
    ?_,?_,hl.has_derivative,hl.c1⟩
  · exact native_hofer_uniform_on_actual_window_of_eventual_cofinal_reindex f g _ (s n) σ u hu he hV
  · exact native_hofer_uniform_on_actual_window_of_eventual_cofinal_reindex (fun k=>fderiv ℝ (f k)) J _
      (s n) σ u hu he hJ

theorem native_hofer_actual_countable_one_subsequence_of_uniform_closed_window_inputs
    (f : ℕ→P→W) (p : ℕ→P) (r : ℕ→ℝ) (K : ℕ→Set W) (N : ℕ→NNReal)
    (U : ℕ→Set P) (B : ℕ→ℝ)
    (hOpen : ∀ n,IsOpen (U n)) (hPad : ∀ n,closedBall (p n) (r n)⊆U n)
    (hC1 : ∀ n j,ContDiffOn ℝ 1 (f j) (U n))
    (hK : ∀ n,IsCompact (K n)) (hRange : ∀ n j,MapsTo (f j) (closedBall (p n) (r n)) (K n))
    (hGrad : ∀ n j z,z∈closedBall (p n) (r n)→‖fderiv ℝ (f j) z‖≤(N n:ℝ))
    (hB : ∀ n,0≤B n)
    (hMod : ∀ n j z,z∈closedBall (p n) (r n)→∀ w,w∈closedBall (p n) (r n)→
        ‖fderiv ℝ (f j) z-fderiv ℝ (f j) w‖≤B n*Real.sqrt (dist z w)) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∀ n,∃ (g : P→W) (D : P→L),
      NativeHoferCRFixedWindowC1Limit (p n) (r n) (K n) (N n) f σ g D := by
  apply native_hofer_actual_countable_one_subsequence_of_every_refinement f p r K N
  intro n s _
  exact native_hofer_CR_fixed_closed_window_actual_C1_subsequence (p n) (r n) (f∘s) (hOpen n) (hPad n)
    (fun j=>hC1 n (s j)) (K n) (hK n) (fun j=>hRange n (s j)) (N n)
    (fun j=>hGrad n (s j)) (B n) (hB n) (fun j=>hMod n (s j))

#print axioms native_hofer_actual_countable_one_subsequence_of_every_refinement
#print axioms native_hofer_actual_countable_one_subsequence_of_uniform_closed_window_inputs
end CannasHarness.Smooth.Ch11HoferNativeBoundary
