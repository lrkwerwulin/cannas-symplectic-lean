import CannasHarness.Chapter10ActualProtectedLocalEndpoint

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch10ActualProtectedLocalSuspension
open CannasHarness.Smooth.Ch10ActualProtectedLocalEndpoint

theorem ActualProtectedTimePreservingEndpointRaw
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E×ℝ→E) {W : Set (E×ℝ)} (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W) (hK : ({0}:Set E)×ˢIcc (0:ℝ) 1⊆W)
    (hFix : ∀t : ℝ,(0,t)∈W→X (0,t)=0) :
    ∃ (P : ActualProtectedModelMotion X W) (e : OpenPartialHomeomorph E E),
      0∈e.source ∧ e 0=0 ∧ e.source⊆ball 0 P.radius ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e.symm (actualProtectedEndpointBackward P) e.target ∧
      (∀ x∈e.source,e x=(P.flow.eval ((x,0),1)).1) ∧
      ∀ x∈e.source,∀ t∈Icc (0:ℝ) 1,(P.flow.eval ((x,0),t)).2=t := by
  obtain ⟨P⟩ := exists_actual_protected_model_motion X hW hX hK hFix
  obtain ⟨e,h0,he,hs,heq,hf,hb,hi⟩ := exists_actual_protected_endpoint P
  refine ⟨P,e,h0,he,hs,hf,hb,hi,(fun x _=>congrFun heq x),?_⟩
  intro x hx t ht
  exact P.clock x (hs hx) t ⟨by linarith [P.pos,ht.1],by linarith [P.pos,ht.2]⟩

#print axioms ActualProtectedTimePreservingEndpointRaw

