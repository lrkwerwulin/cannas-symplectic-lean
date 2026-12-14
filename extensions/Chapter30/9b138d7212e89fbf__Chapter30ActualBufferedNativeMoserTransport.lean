import CannasHarness.Chapter30ActualNativeBufferedMoserFlow
import CannasHarness.Chapter28ActualNativeMoserPencilTransport

/-! Actual compact native Moser comparison from an open buffered
pencil and a true primitive. No flow, contraction equation,
time-one morphism or transport equation is a supplied premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCompactMoser
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserPencilTransport

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q] [T2Space Q] [CompactSpace Q]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "T" => Icc (0:ℝ) 1
local notation "A₂" => E [⋀^Fin 2]→L[ℝ]ℝ

theorem exists_actual_buffered_native_moser_diffeomorphism
    (P : ℝ→Form E Q 2) (α : Form E Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q)
    (hTime : ∀ s∈T,∀ q : Q,Form.exteriorDerivative (P s) q=0 ∧
      HasDerivAt (fun t : ℝ => (show A₂ from P t q))
        (show A₂ from Form.exteriorDerivative α q) s) :
    ∃ e : Q ≃ₘ⟮IE,IE⟯ Q, Form.pullback e (P 1)=P 0 := by
  obtain ⟨F,hFs,hF0,hFD,e,he⟩ := exists_actual_buffered_native_moser_flow_and_endpoint
    P α hα hP hND
  let vel := actualNativeMoserInverseField P α
  have hWide (s : ℝ) (hs : s∈T) : s∈Icc (-1:ℝ) 2 :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hf : (e : Q→Q)=(fun q=>F (1,q)) := funext he
  have h0 : (fun q=>F (0,q))=(id : Q→Q) := funext hF0
  refine ⟨e,?_⟩
  funext x
  rw [hf]
  have h := actualNativeMoserPencil_pullback_constant P α F hFs univ univ isOpen_univ vel
    (fun p s y hy _ => (hP p).contDiffAt
      ((isOpen_univ.prod (chartAt E p).open_target).mem_nhds ⟨mem_univ s,hy⟩))
    (fun p y hy _ => (hα p).contDiffAt ((chartAt E p).open_target.mem_nhds hy))
    (fun q _ s hs => ⟨mem_univ _,hFD s hs q⟩)
    (fun s hs q _ v => actualNativeMoserInverseField_contraction_eval P α s q (hND s (hWide s hs) q) v)
    (fun s hs q _=>hTime s hs q) x (mem_univ _) 1 ⟨by norm_num,le_rfl⟩
  rw [h0] at h
  refine h.trans ?_
  ext v
  change P 0 x (mfderiv IE IE (id:Q→Q) x ∘ v)=P 0 x v
  rw [mfderiv_id]
  rfl

#print axioms exists_actual_buffered_native_moser_diffeomorphism
end CannasHarness.Smooth.Ch30ActualCompactMoser
