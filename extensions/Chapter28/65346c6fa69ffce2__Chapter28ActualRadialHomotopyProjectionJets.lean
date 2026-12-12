import CannasHarness.Chapter28ActualStockRadialOpenTime

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualRadialHomotopyProjectionJets

variable {Y E M:Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I𝓡" => 𝓘(ℝ,ℝ)
local notation "I𝕥" => (ModelWithCorners.prod I𝓡 Iₘ)

/-- Native time velocity of the original two-variable homotopy. -/
def actualRadialTimeVelocity (R:ℝ×M→M) (s:ℝ) (p:M) : E :=
  let T : ℝ→L[ℝ]E := mfderiv I𝓡 Iₘ (fun t:ℝ↦R (t,p)) s
  T 1

/-- Native spatial derivative of the same original homotopy. -/
def actualRadialSpatialJet (R:ℝ×M→M) (s:ℝ) (p:M) : E→L[ℝ]E :=
  mfderiv Iₘ Iₘ (fun x:M↦R (s,x)) p

/-- On the genuine open spacetime carrier the two derivatives
of the original radial map have the literal transverse values
dictated by q(R(s,p))=s·q(p). No endpoint extension by choice. -/
theorem actualRadialHomotopy_projectionJets
    (q:M→Y) (O:Set M) (hO:IsOpen O) (hq:ContMDiffOn Iₘ Iᵧ ∞ q O)
    (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T) (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hGood:∀z∈T,z.2∈O ∧ R z∈O ∧ q (R z)=z.1 • q z.2)
    (s:ℝ) (p:M) (hp:(s,p)∈T) :
    let A : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q (R (s,p))
    let B : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
    A (actualRadialTimeVelocity R s p)=q p ∧
      ∀u:E,A (actualRadialSpatialJet R s p u)=s • B u := by
  let A : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q (R (s,p))
  let B : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
  let jt : ℝ→ℝ×M := fun t↦(t,p)
  let jx : M→ℝ×M := fun x↦(s,x)
  have ht : ContMDiff I𝓡 I𝕥 ∞ jt := contMDiff_id.prodMk contMDiff_const
  have hx : ContMDiff Iₘ I𝕥 ∞ jx := contMDiff_const.prodMk contMDiff_id
  have hRt : ContMDiffAt I𝕥 Iₘ ∞ R (s,p) := (hR (s,p) hp).contMDiffAt (hT.mem_nhds hp)
  have hQA : MDifferentiableAt Iₘ Iᵧ q (R (s,p)) :=
    ((hq _ (hGood (s,p) hp).2.1).contMDiffAt (hO.mem_nhds (hGood (s,p) hp).2.1)).mdifferentiableAt (by simp)
  have hQB : MDifferentiableAt Iₘ Iᵧ q p :=
    ((hq p (hGood (s,p) hp).1).contMDiffAt (hO.mem_nhds (hGood (s,p) hp).1)).mdifferentiableAt (by simp)
  let f : ℝ→M := R ∘ jt
  let g : M→M := R ∘ jx
  let L₀ : ℝ→L[ℝ]Y := (ContinuousLinearMap.id ℝ ℝ).smulRight (q p)
  let L₁ : Y→L[ℝ]Y := s • ContinuousLinearMap.id ℝ Y
  have hE₀ : q ∘ f =ᶠ[𝓝 s] (L₀:ℝ→Y) := by
    filter_upwards [ht.continuous.continuousAt.preimage_mem_nhds (hT.mem_nhds hp)] with t h
    exact (hGood (t,p) h).2.2
  have hE₁ : q ∘ g =ᶠ[𝓝 p] (L₁:Y→Y) ∘ q := by
    filter_upwards [hx.continuous.continuousAt.preimage_mem_nhds (hT.mem_nhds hp)] with x h
    exact (hGood (s,x) h).2.2
  have hD₀ : (mfderiv I𝓡 Iᵧ (L₀:ℝ→Y) s:ℝ→L[ℝ]Y)=L₀ := by
    rw [mfderiv_eq_fderiv]
    exact L₀.hasFDerivAt.fderiv
  have hD₁ : (mfderiv Iᵧ Iᵧ (L₁:Y→Y) (q p):Y→L[ℝ]Y)=L₁ := by
    rw [mfderiv_eq_fderiv]
    exact L₁.hasFDerivAt.fderiv
  have hCL₁ : MDifferentiableAt Iᵧ Iᵧ (L₁:Y→Y) (q p) := L₁.hasFDerivAt.differentiableAt.mdifferentiableAt
  have h₀ : A.comp (mfderiv I𝓡 Iₘ f s)=L₀ := by
    have hD := mfderiv_comp s hQA ((hRt.comp s (ht s)).mdifferentiableAt (by simp))
    exact hD.symm.trans ((hE₀.mfderiv_eq (I:=I𝓡) (I':=Iᵧ)).trans hD₀)
  have h₁ : A.comp (actualRadialSpatialJet R s p)=L₁.comp B := by
    have hD := mfderiv_comp p hQA ((hRt.comp p (hx p)).mdifferentiableAt (by simp))
    have hP := mfderiv_comp p hCL₁ hQB
    rw [hD₁] at hP
    exact hD.symm.trans ((hE₁.mfderiv_eq (I:=Iₘ) (I':=Iᵧ)).trans hP)
  refine ⟨?_,?_⟩
  · have h := congrArg (fun K:ℝ→L[ℝ]Y↦K 1) h₀
    have hL : L₀ 1=q p := by simp [L₀]
    change A (actualRadialTimeVelocity R s p)=L₀ 1 at h
    exact h.trans hL
  · intro u
    exact congrArg (fun K:E→L[ℝ]Y↦K u) h₁

end CannasHarness.Chapter28ActualRadialHomotopyProjectionJets
