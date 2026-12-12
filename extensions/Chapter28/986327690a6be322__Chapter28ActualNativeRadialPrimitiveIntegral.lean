import CannasHarness.Chapter28ActualRadialHomotopyProjectionJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped Manifold ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualRadialHomotopyProjectionJets

variable {Y E M:Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I𝕥" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) Iₘ)
local notation "A₂" => (Y [⋀^Fin 2]→L[ℝ]ℝ)
local notation "I" => Icc (0:ℝ) 1

/-- Evaluation of the literal interval-integrated form, with the
correct degree-one factor multiplying the original two-form. -/
theorem actualRadialPrimitive_eval_integral
    (W:Set Y) (hW:Convex ℝ W) (B:Y→A₂) (hB:ContDiffOn ℝ ∞ B W)
    (h0:(0:Y)∈W) (x:Y) (hx:x∈W) (u:Y) :
    actualConvexRadialOneForm B 0 x ![u]=∫t : ℝ in 0..1,t * B (t • x) ![x,u] := by
  let F := fun t:ℝ↦actualConvexRadialTwoFormIntegrand B 0 (x,t)
  let ev := actualRadialAltEval ![u]
  have hS := actualConvexRadialTwoFormIntegrand_smooth W hW B hB 0 h0
  have hC : ContinuousOn F I := hS.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht↦⟨hx,ht⟩)
  have hi := hC.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  change ev (∫t : ℝ in 0..1,F t)=_
  rw [←ev.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t _
  change t • B (actualConvexRadialPoint 0 (x,t)) ![x-0,u]=_
  simp [actualConvexRadialPoint,smul_eq_mul]

/-- The actual original integrand evaluates the physical
comparison tensor against the true time and spatial jets. -/
def actualNativeRadialPhysicalIntegrand (R:ℝ×M→M) (Δ:Form E M 2) (p:M) (u:E) (t:ℝ) : ℝ :=
  Form.eval₂ Δ (R (t,p)) (actualRadialTimeVelocity (E:=E) R t p) (actualRadialSpatialJet (E:=E) R t p u)

theorem actualRadialOriginalIntegrand_eq_transverse
    (q:M→Y) (O:Set M) (hO:IsOpen O) (hq:ContMDiffOn Iₘ Iᵧ ∞ q O)
    (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T) (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hGood:∀z∈T,z.2∈O ∧ R z∈O ∧ q (R z)=z.1 • q z.2)
    (B:Y→A₂) (Δ:Form E M 2)
    (hΔ:∀p∈O,∀u v:E,let D : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
      Form.eval₂ Δ p u v=B (q p) ![D u,D v])
    (s:ℝ) (p:M) (hp:(s,p)∈T) (u:E) :
    let D : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
    actualNativeRadialPhysicalIntegrand R Δ p u s=s * B (s • q p) ![q p,D u] := by
  let D : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
  let A : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q (R (s,p))
  let V := actualRadialTimeVelocity (E:=E) R s p
  let J := actualRadialSpatialJet (E:=E) R s p u
  have h := actualRadialHomotopy_projectionJets q O hO hq R T hT hR hGood s p hp
  have hFun : ![A V,A J]=![q p,s • D u] := by
    funext i
    fin_cases i
    · exact h.1
    · exact h.2 u
  have hB : B (q (R (s,p)))=B (s • q p) := congrArg B (hGood (s,p) hp).2.2
  change actualNativeRadialPhysicalIntegrand R Δ p u s=s • B (s • q p) ![q p,D u]
  calc
    _=B (q (R (s,p))) ![A V,A J] := hΔ (R (s,p)) (hGood (s,p) hp).2.1 V J
    _=B (s • q p) ![q p,s • D u] := congrArg₂ (fun f:A₂↦fun w:Fin 2→Y↦f w) hB hFun
    _=_ := by
      have hvec : Function.update ![q p,D u] 1 (s • D u)=![q p,s • D u] := by
        funext i
        fin_cases i <;> simp
      have hv := (B (s • q p)).map_update_smul ![q p,D u] 1 s (D u)
      have hz : Function.update ![q p,D u] 1 (D u)=![q p,D u] := by
        funext i
        fin_cases i <;> simp
      rwa [hvec,hz] at hv

/-- The existing literal transverse radial primitive integrates
the actual full original form along the unchanged original
radial homotopy. This is a pointwise identity, including the
true original degenerating phases. -/
theorem actualRadialOriginalPrimitive_eq_physicalIntegral
    (q:M→Y) (O:Set M) (hO:IsOpen O) (hq:ContMDiffOn Iₘ Iᵧ ∞ q O)
    (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T) (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hGood:∀z∈T,z.2∈O ∧ R z∈O ∧ q (R z)=z.1 • q z.2)
    (hStrip:∀s∈I,∀p∈O,(s,p)∈T)
    (B:Y→A₂) (W:Set Y) (hW:Convex ℝ W) (hB:ContDiffOn ℝ ∞ B W) (h0:(0:Y)∈W)
    (hQ:MapsTo q O W) (Δ:Form E M 2) (a:Form E M 1)
    (hΔ:∀p∈O,∀u v:E,let D : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
      Form.eval₂ Δ p u v=B (q p) ![D u,D v])
    (hA:∀p∈O,a p=Form.pullback (E:=E) q
      (show Form Y Y 1 from actualConvexRadialOneForm B 0) p)
    (p:M) (hp:p∈O) (u:E) :
    Form.eval₁ a p u=∫s : ℝ in 0..1,actualNativeRadialPhysicalIntegrand R Δ p u s := by
  let D : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
  unfold Form.eval₁
  rw [hA p hp]
  let B₀ := actualConvexRadialOneForm B 0 (q p)
  change B₀ (D ∘ ![u])=_
  have hv : D ∘ ![u]=![D u] := by funext i; fin_cases i; rfl
  rw [hv]
  change actualConvexRadialOneForm B 0 (q p) ![D u]=_
  rw [actualRadialPrimitive_eval_integral W hW B hB h0 (q p) (hQ hp) (D u)]
  refine intervalIntegral.integral_congr ?_
  intro s hs
  have hs' : s∈I := by simpa only [uIcc_of_le zero_le_one] using hs
  exact (actualRadialOriginalIntegrand_eq_transverse q O hO hq R T hT hR hGood B Δ hΔ
    s p (hStrip s hs' p hp) u).symm

end CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral
