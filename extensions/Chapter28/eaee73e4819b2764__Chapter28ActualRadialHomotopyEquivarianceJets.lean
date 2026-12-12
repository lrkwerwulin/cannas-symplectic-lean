import CannasHarness.Chapter28ActualRadialHomotopyProjectionJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualRadialHomotopyEquivarianceJets
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualRadialHomotopyProjectionJets

variable {G D E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I𝓡" => 𝓘(ℝ,ℝ)
local notation "I𝕥" => (ModelWithCorners.prod I𝓡 Iₘ)

omit [Group G] in
/-- Each separate restriction of the original radial family
has actual native smoothness at the corresponding point. -/
theorem actualRadialHomotopy_smoothAt_slices
    (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T) (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (s:ℝ) (p:M) (hp:(s,p)∈T) :
    ContMDiffAt I𝓡 Iₘ ∞ (fun t:ℝ↦R (t,p)) s ∧
      ContMDiffAt Iₘ Iₘ ∞ (fun x:M↦R (s,x)) p := by
  have h := (hR (s,p) hp).contMDiffAt (hT.mem_nhds hp)
  have ht : ContMDiff I𝓡 I𝕥 ∞ (fun t:ℝ↦(t,p)) := contMDiff_id.prodMk contMDiff_const
  have hx : ContMDiff Iₘ I𝕥 ∞ (fun x:M↦(s,x)) := contMDiff_const.prodMk contMDiff_id
  exact ⟨h.comp s (ht s),h.comp p (hx p)⟩

/-- Full-group equivariance differentiates in time and space
on the true original open spacetime carrier, not merely at the
identity or within the angular subgroup. -/
theorem actualRadialHomotopy_equivariantJets
    (ψ:SmoothAction D G E M) (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T)
    (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hEq:∀z∈T,∀g:G,(z.1,ψ.action g z.2)∈T ∧ R (z.1,ψ.action g z.2)=ψ.action g (R z))
    (s:ℝ) (p:M) (hp:(s,p)∈T) (g:G) :
    let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) (R (s,p))
    let B : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
    actualRadialTimeVelocity R s (ψ.action g p)=A (actualRadialTimeVelocity R s p) ∧
      ∀u:E,actualRadialSpatialJet R s (ψ.action g p) (B u)=A (actualRadialSpatialJet R s p u) := by
  let φ := ψ.action g
  let A : E→L[ℝ]E := mfderiv Iₘ Iₘ φ (R (s,p))
  let B : E→L[ℝ]E := mfderiv Iₘ Iₘ φ p
  let ft : ℝ→M := fun t↦R (t,p)
  let gt : ℝ→M := fun t↦R (t,φ p)
  let fx : M→M := fun x↦R (s,x)
  have ht : Continuous (fun t:ℝ↦(t,p)) := continuous_id.prodMk continuous_const
  have hx : Continuous (fun x:M↦(s,x)) := continuous_const.prodMk continuous_id
  have hT₀ := actualRadialHomotopy_smoothAt_slices R T hT hR s p hp
  have hT₁ := actualRadialHomotopy_smoothAt_slices R T hT hR s (φ p) (hEq (s,p) hp g).1
  have hφ : ContMDiff Iₘ Iₘ ∞ φ := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEt : gt=ᶠ[𝓝 s] φ ∘ ft := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hT.mem_nhds hp)] with t h
    exact (hEq (t,p) h g).2
  have hEx : fx ∘ φ=ᶠ[𝓝 p] φ ∘ fx := by
    filter_upwards [hx.continuousAt.preimage_mem_nhds (hT.mem_nhds hp)] with x h
    exact (hEq (s,x) h g).2
  have hDt : (mfderiv I𝓡 Iₘ gt s:ℝ→L[ℝ]E)=A.comp (mfderiv I𝓡 Iₘ ft s) :=
    (hEt.mfderiv_eq (I:=I𝓡) (I':=Iₘ)).trans
      (mfderiv_comp s ((hφ _).mdifferentiableAt (by simp)) (hT₀.1.mdifferentiableAt (by simp)))
  have hDx : (actualRadialSpatialJet R s (φ p)).comp B=A.comp (actualRadialSpatialJet R s p) := by
    have hB := mfderiv_comp p (hT₁.2.mdifferentiableAt (by simp)) ((hφ p).mdifferentiableAt (by simp))
    have hA := mfderiv_comp p ((hφ _).mdifferentiableAt (by simp)) (hT₀.2.mdifferentiableAt (by simp))
    exact hB.symm.trans ((hEx.mfderiv_eq (I:=Iₘ) (I':=Iₘ)).trans hA)
  exact ⟨congrArg (fun Q:ℝ→L[ℝ]E↦Q 1) hDt,fun u↦congrArg (fun Q:E→L[ℝ]E↦Q u) hDx⟩

/-- The actual native differential sends original fundamental
vectors to original fundamental vectors under the radial map. -/
theorem actualRadialHomotopy_fundamental
    (ψ:SmoothAction D G E M) (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T)
    (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hEq:∀z∈T,∀g:G,(z.1,ψ.action g z.2)∈T ∧ R (z.1,ψ.action g z.2)=ψ.action g (R z))
    (s:ℝ) (p:M) (hp:(s,p)∈T) (u:D) :
    actualRadialSpatialJet (E:=E) R s p (ψ.fundamental u p:E)=(ψ.fundamental u (R (s,p)):E) := by
  let f : M→M := fun x↦R (s,x)
  let o₀ : G→M := fun g↦ψ.action g p
  let o₁ : G→M := fun g↦ψ.action g (R (s,p))
  have ho : ContMDiff Iɢ Iₘ ∞ o₀ := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h0 : o₀ 1=p := ψ.one p
  have hEq' : f ∘ o₀=o₁ := funext (fun g↦(hEq (s,p) hp g).2)
  have hF : MDifferentiableAt Iₘ Iₘ f (o₀ 1) :=
    h0 ▸ (actualRadialHomotopy_smoothAt_slices R T hT hR s p hp).2.mdifferentiableAt (by simp)
  have h := mfderiv_comp (1:G) hF ((ho (1:G)).mdifferentiableAt (by simp))
  have hJ := congrArg (fun V:D→L[ℝ]E↦V u) h
  let jet : M→E→L[ℝ]E := fun x↦mfderiv Iₘ Iₘ f x
  have hh : jet (o₀ 1)=jet p := congrArg jet h0
  change (mfderiv Iɢ Iₘ (f ∘ o₀) (1:G):D→L[ℝ]E) u=jet (o₀ 1) ((mfderiv Iɢ Iₘ o₀ (1:G):D→L[ℝ]E) u) at hJ
  rw [hEq',hh] at hJ
  exact hJ.symm

end CannasHarness.Chapter28ActualRadialHomotopyEquivarianceJets
