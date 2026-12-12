import CannasHarness.Chapter11HoferNativeBubbleActualGradient
import CannasHarness.Chapter11HoferNativeNormalizedAffineBubbleLimit

/-! A max-normalized first jet need not normalize the same column at
each index. A genuine given limit supplies a fixed nonzero limiting
column. This is a continuity argument, not subsequence extraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem native_bubble_max_normalized_has_one_limit_column
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (hJets : NativeBubbleFirstJets (E:=E) uₙ aₙ u a) (z : P)
    (speed : TB→ℝ) (hSpeed : Continuous speed)
    (hNorm : Tendsto (fun n=>nativeBubbleGradientSize speed (uₙ n) (aₙ n) z) atTop (𝓝 1)) :
    ∃ v : P,(v=domainS∨v=domainT) ∧ nativeBubbleColumnSize speed u a z v=1 ∧
      Tendsto (fun n=>nativeBubbleColumnSize speed (uₙ n) (aₙ n) z v) atTop (𝓝 1) := by
  have hCol (v : P) : Tendsto (fun n=>nativeBubbleColumnSize speed (uₙ n) (aₙ n) z v) atTop
      (𝓝 (nativeBubbleColumnSize speed u a z v)) :=
    (hJets.real_columns z v).norm.add (hSpeed.continuousAt.tendsto.comp (hJets.tangent_columns z v))
  have hMax : Tendsto (fun n=>nativeBubbleGradientSize speed (uₙ n) (aₙ n) z) atTop
      (𝓝 (nativeBubbleGradientSize speed u a z)) := (hCol domainS).max (hCol domainT)
  have heq : max (nativeBubbleColumnSize speed u a z domainS)
      (nativeBubbleColumnSize speed u a z domainT)=1 := tendsto_nhds_unique hMax hNorm
  rcases le_total (nativeBubbleColumnSize speed u a z domainS)
    (nativeBubbleColumnSize speed u a z domainT) with h|h
  · rw [max_eq_right h] at heq
    exact ⟨domainT,Or.inr rfl,heq,heq ▸ hCol domainT⟩
  · rw [max_eq_left h] at heq
    exact ⟨domainS,Or.inl rfl,heq,heq ▸ hCol domainS⟩

/-- Bridge to the exact native full-plane transfer when normalized
derivative size was defined by the maximum of two true columns. -/
theorem actual_native_max_normalized_affine_bubble_whole_plane
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (U : ℕ→Set P) (hU : ∀ n,IsOpen (U n))
    (b : ℕ→P) (ρ shift : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (hEx : ∀ z : P,∀ᶠ n : ℕ in atTop,nativeBubbleAffine (b n) (ρ n) z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hCRₙ : ∀ n z, z∈U n→CylindricalCRAt α R (J (uₙ n z)) (uₙ n) (aₙ n) z)
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hJets : NativeBubbleFirstJets (E:=E) (fun n=>nativeBubbleProjection (uₙ n) (b n) (ρ n))
      (fun n=>nativeBubbleHeight (aₙ n) (b n) (ρ n) (shift n)) u a)
    (z : P) (speed : TB→ℝ) (hSpeed : Continuous speed)
    (hZero : ∀ p : M,speed (⟨p,0⟩ : TB)=0)
    (hNorm : Tendsto (fun n=>nativeBubbleGradientSize speed (nativeBubbleProjection (uₙ n) (b n) (ρ n))
      (nativeBubbleHeight (aₙ n) (b n) (ρ n) (shift n)) z) atTop (𝓝 1))
    (K : ℝ≥0∞) (hK : K<(∞:ℝ≥0∞))
    (hBudget : ∀ n,actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)≤K) :
    ∃ F : NativeWholePlaneCRMap α R (fun p w=>J p w),
      F.u=u ∧ F.a=a ∧ nativeBubbleGradientSize speed F.u F.a z=1 ∧
      (∃ x y : P,(F.a x,F.u x)≠(F.a y,F.u y)) ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)≤K ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞:ℝ≥0∞) := by
  obtain ⟨v,_,_,hv⟩ := native_bubble_max_normalized_has_one_limit_column hJets z speed hSpeed hNorm
  obtain ⟨F,hFu,hFa,hNon,hE,hFin⟩ :=
    actual_native_normalized_affine_bubble_whole_plane α hα R J hJC U hU b ρ shift hρ hEx
      huₙ haₙ hCRₙ hu ha hJets z v speed hSpeed hZero hv K hK hBudget
  have hCol (w : P) : Tendsto (fun n=>nativeBubbleColumnSize speed
      (nativeBubbleProjection (uₙ n) (b n) (ρ n))
      (nativeBubbleHeight (aₙ n) (b n) (ρ n) (shift n)) z w) atTop
      (𝓝 (nativeBubbleColumnSize speed u a z w)) :=
    (hJets.real_columns z w).norm.add (hSpeed.continuousAt.tendsto.comp (hJets.tangent_columns z w))
  have hSize : nativeBubbleGradientSize speed u a z=1 :=
    tendsto_nhds_unique ((hCol domainS).max (hCol domainT)) hNorm
  exact ⟨F,hFu,hFa,by rwa [hFu,hFa],hNon,hE,hFin⟩

#print axioms native_bubble_max_normalized_has_one_limit_column
#print axioms actual_native_max_normalized_affine_bubble_whole_plane
end CannasHarness.Smooth.Ch11HoferNativeBubble
