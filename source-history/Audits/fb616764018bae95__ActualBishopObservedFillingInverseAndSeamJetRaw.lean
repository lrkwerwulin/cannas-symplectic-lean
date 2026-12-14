import CannasHarness.Chapter11HoferNativeBishopActualObservedSeamFillingJetBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_compact_observed_filling_inverse_and_true_seam_jet_bound_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    {Q : Set P} (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K⊆Q)
    (hι : ContMDiffOn IP IE ∞ ι Q)
    (hImm : ∀ p∈K,Function.Injective (mfderiv IP IE ι p))
    (hObs : ∀ p∈K,Function.Injective (mfderiv IE IV j (ι p))) :
    (∃ B>0,∀ p∈K,∀ w : P,‖w‖≤B*‖(show V from mfderiv IE IV j (ι p) (mfderiv IP IE ι p w))‖) ∧
    ∃ C>0,∀ (n : ℕ) (t : ℝ),
      let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
      let f := fun z=>F.filling (n+S.tail) (T z)
      f ((0,t):P)∈K ∧
      deriv (fun s : ℝ=>F.filling (n+S.tail) (T ((0,s):P))) t=fderiv ℝ f ((0,t):P) domainT ∧
      ‖fderiv ℝ f ((0,t):P) domainT‖≤C := by
  obtain ⟨B,hB,hA⟩ := native_bishop_compact_actual_observed_filling_derivative_inverse_bound
    ι j hj hK hQ hKQ hι hImm hObs
  obtain ⟨C,hC,hD⟩ := actual_native_bishop_all_selected_cayley_seam_filling_tangent_cap
    F hr j hj S hQ hK hKQ hι hImm hObs
  refine ⟨⟨B,hB,?_⟩,C,hC,?_⟩
  · intro p hp w
    have h := (hA p hp).2.2 w
    rw [(hA p hp).2.1] at h
    exact h
  · intro n t
    exact ⟨(hD n t).1,(hD n t).2.1.deriv,(hD n t).2.2⟩

#print axioms actual_compact_observed_filling_inverse_and_true_seam_jet_bound_raw

