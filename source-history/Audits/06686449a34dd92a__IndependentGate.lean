import CannasHarness.Chapter30ActualBufferedNativeMoserTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCompactMoser
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

namespace IndependentGate

theorem actual_plateau_and_outside_buffer :
    actualMoserClockWeight 0=1 ∧ actualMoserClockWeight 1=1 ∧
    actualMoserClockWeight (-1)=0 ∧ actualMoserClockWeight 2=0 := by
  exact ⟨actual_moser_clock_weight_one 0 ⟨le_rfl,by norm_num⟩,
    actual_moser_clock_weight_one 1 ⟨by norm_num,le_rfl⟩,
    actual_moser_clock_weight_zero_off (-1) (by norm_num [Set.mem_Icc]),
    actual_moser_clock_weight_zero_off 2 (by norm_num [Set.mem_Icc])⟩

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ Q] [T2Space Q] [CompactSpace Q]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "A₂" => E₂ [⋀^Fin 2]→L[ℝ]ℝ
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I₂

theorem literal_actual_compact_two_dimensional_native_flow
    (P : ℝ→Form E₂ Q 2) (α : Form E₂ Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E₂ => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E₂ q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q) :
    ∃ F : ℝ×Q→Q, ContMDiff IS I₂ ∞ F ∧ (∀ q,F (0,q)=q) ∧
      (∀ (s : ℝ), s∈Icc (0:ℝ) 1 → ∀ q : Q,
        (mfderiv 𝓘(ℝ,ℝ) I₂ (fun t : ℝ=>F (t,q)) s : ℝ→L[ℝ]E₂) (1:ℝ)=
          actualNativeMoserInverseField P α s (F (s,q))) ∧
      ∃ e : Q ≃ₘ⟮I₂,I₂⟯ Q, ∀ q,e q=F (1,q) :=
  exists_actual_buffered_native_moser_flow_and_endpoint P α hα hP hND

theorem literal_actual_compact_two_dimensional_transport
    (P : ℝ→Form E₂ Q 2) (α : Form E₂ Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E₂ => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E₂ q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q)
    (hD : ∀ s∈Icc (0:ℝ) 1,∀ q : Q,Form.exteriorDerivative (P s) q=0 ∧
      HasDerivAt (fun t : ℝ => (show A₂ from P t q))
        (show A₂ from Form.exteriorDerivative α q) s) :
    ∃ e : Q ≃ₘ⟮I₂,I₂⟯ Q, Form.pullback e (P 1)=P 0 :=
  exists_actual_buffered_native_moser_diffeomorphism P α hα hP hND hD

#print axioms actual_plateau_and_outside_buffer
#print axioms literal_actual_compact_two_dimensional_native_flow
#print axioms literal_actual_compact_two_dimensional_transport
end IndependentGate
